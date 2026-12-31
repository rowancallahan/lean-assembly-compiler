-- SPDX-License-Identifier: GPL-2.0-only
import Alike
import ProgramDesk
/-! # The base: what it does with a record, as Lean definitions
As `obey` in ../../proofs/Base.lean, for three programs, of which program 2 gives the next records, and with a wait for a key or the clock. That the machine code does this: `obey_same` and `machine_right` in ../base. -/
namespace Desk
def SIZE : Nat := 33554432
def OUT : Nat := 2097152
def CELLS : Nat := 18874368
/-- the memory of the base; and the lines of the screen, as they were drawn last -/
structure Mach where
  mem : Nat → UInt8
  screen : Nat → List UInt8
def look (m : Nat → UInt8) (a n : Nat) : List UInt8 := (List.range' a n).map m
def write (m : Nat → UInt8) (a : Nat) (l : List UInt8) : Nat → UInt8 := fun i => if a ≤ i ∧ i < a + l.length then l.getD (i - a) 0 else m i
def le4 (n : Nat) : List UInt8 := [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]
def le8 (n : Nat) : List UInt8 := le4 n ++ le4 (n / 4294967296)
def program : Nat → List UInt8 → List UInt8
  | 0 => Step.m | 1 => Paint.m | _ => Loop.m
inductive Next where | go (M : Mach) | again (M : Mach) (r : List UInt8) | wait | stop
/-- one record. `wide`: the bytes from line to line of the screen, `high`: its lines -/
def obey (wide high : Nat) (M : Mach) (r : List UInt8) : Next :=
  let a := four r 0; let b := four r 4; let c := four r 8; let k := four r 12
  if r.length < 16 then .stop
  else if k = 1 then if (a + c ≤ SIZE ∧ b + c ≤ SIZE) ∧ (a + c ≤ b ∨ b + c ≤ a) then .go { M with mem := write M.mem b (look M.mem a c) } else .stop
  else if k = 2 then if a + 8 ≤ SIZE then .go { M with mem := write M.mem a (slice r 4 8) } else .stop
  else if k = 3 then
    if b ≤ 1048576 ∧ a < 3 then
      let o := program a (look M.mem 0 b)
      if 2097152 < o.length then .stop      -- nano's limit for a list; `screen_is` says that it never comes to this
      else if a = 2 then (if o = [] then .stop else .again M o) else .go { M with mem := write (write M.mem OUT o) CELLS (le8 0 ++ le8 o.length) }
    else .stop
  else if k = 5 then .wait
  else if k % 256 = 6 ∧ (a + c * (k / 256) ≤ SIZE ∧ (k / 256 ≤ wide ∧ b + c ≤ high)) then .go { M with screen := fun l => if b ≤ l ∧ l < b + c then look M.mem (a + (l - b) * (k / 256)) (k / 256) else M.screen l }
  else .stop
/-- what the wait leaves in the memory: a key and a 0; or, behind the last key, a 1 and the time -/
def hear (M : Mach) : Event → Mach
  | .key k => { M with mem := write M.mem (CELLS + 24) (le8 k ++ le8 0) }
  | .tick t => { M with mem := write M.mem (CELLS + 32) (le8 1 ++ t) }
/-- record after record: the machine `M`, with the records `r` to do, hears the events `es` and then waits, as `M'`. A machine that stops, or never waits again, has no `M'`. Each event is heard at a wait, so with the beginnings of `es` this speaks of every wait -/
inductive Runs (wide high : Nat) : Mach → List UInt8 → List Event → Mach → Prop where
  | go {M M1 M' r es} : obey wide high M (r.take 16) = .go M1 → Runs wide high M1 (r.drop 16) es M' → Runs wide high M r es M'
  | again {M M1 M' r r1 es} : obey wide high M (r.take 16) = .again M1 r1 → Runs wide high M1 r1 es M' → Runs wide high M r es M'
  | hears {M M' r e es} : obey wide high M (r.take 16) = .wait → Runs wide high (hear M e) (r.drop 16) es M' → Runs wide high M r (e :: es) M'
  | waits {M r} : obey wide high M (r.take 16) = .wait → Runs wide high M r [] M
/-- it has at most one end -/
theorem runs_once {wide high M r es A B} (h : Runs wide high M r es A) (k : Runs wide high M r es B) : A = B := by
  induction h with
  | go h _ ih => cases k with | go k k' => rw [h] at k; cases k; exact ih k' | again k _ => rw [h] at k; cases k | hears k _ => rw [h] at k; cases k | waits k => rw [h] at k; cases k
  | again h _ ih => cases k with | go k _ => rw [h] at k; cases k | again k k' => rw [h] at k; cases k; exact ih k' | hears k _ => rw [h] at k; cases k | waits k => rw [h] at k; cases k
  | hears h _ ih => cases k with | go k _ => rw [h] at k; cases k | again k _ => rw [h] at k; cases k | hears k k' => exact ih k'
  | waits h => cases k with | go k _ => rw [h] at k; cases k | again k _ => rw [h] at k; cases k | waits k => rfl

/-! ## Memory -/
theorem look_len (m a n) : (look m a n).length = n := by simp [look]
theorem look_get (m : Nat → UInt8) (a n i : Nat) (h : i < n) : (look m a n).getD i 0 = m (a + i) := by simp [look, List.getD_eq_getElem?_getD, List.getElem?_range' h]
theorem look_out (m : Nat → UInt8) (a n i : Nat) (h : n ≤ i) : (look m a n).getD i 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [look_len]; exact h)]; rfl
theorem same_list {l r : List UInt8} (h : l.length = r.length) (g : ∀ i < l.length, l.getD i 0 = r.getD i 0) : l = r := by
  apply List.ext_getElem h; intro i h1 h2; have := g i h1; simpa [List.getD_eq_getElem?_getD, h1, h2] using this
theorem write_in (m : Nat → UInt8) (a : Nat) (l : List UInt8) (i : Nat) (h : i < l.length) : write m a l (a + i) = l.getD i 0 := by unfold write; rw [if_pos (by omega), Nat.add_sub_cancel_left]
theorem write_at (m : Nat → UInt8) (a : Nat) (l : List UInt8) (i : Nat) (h : a ≤ i ∧ i < a + l.length) : write m a l i = l.getD (i - a) 0 := if_pos h
theorem write_off (m : Nat → UInt8) (a : Nat) (l : List UInt8) (i : Nat) (h : ¬(a ≤ i ∧ i < a + l.length)) : write m a l i = m i := if_neg h
theorem look_write (m : Nat → UInt8) (a : Nat) (l : List UInt8) : look (write m a l) a l.length = l :=
  same_list (look_len ..) fun i h => by rw [look_len] at h; rw [look_get _ _ _ _ h, write_in _ _ _ _ h]
theorem look_congr {m m' : Nat → UInt8} {a n : Nat} (h : ∀ i, a ≤ i → i < a + n → m i = m' i) : look m a n = look m' a n :=
  same_list (by rw [look_len, look_len]) fun i hi => by rw [look_len] at hi; rw [look_get _ _ _ _ hi, look_get _ _ _ _ hi]; exact h _ (by omega) (by omega)
theorem look_look (m : Nat → UInt8) (a n b k : Nat) (h : b + k ≤ n) : slice (look m a n) b k = look m (a + b) k :=
  same_list (by rw [slice_len, look_len]) fun i hi => by rw [slice_len] at hi; rw [slice_get _ _ _ _ hi, look_get _ _ _ _ (by omega), look_get _ _ _ _ hi, Nat.add_assoc]

/-! ## Records -/
def record (k a b c : Nat) : List UInt8 := le4 a ++ le4 b ++ le4 c ++ le4 k
theorem record_len (k a b c) : (record k a b c).length = 16 := rfl
theorem four_le (l r : List UInt8) (n i : Nat) (hi : l.length = i) (hn : n < 4294967296) : four (l ++ le4 n ++ r) i = n := by
  subst hi
  have g : ∀ j, at' (l ++ le4 n ++ r) (l.length + j) = at' (le4 n ++ r) j := by
    intro j; unfold at'; rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have g0 := g 0; rw [Nat.add_zero] at g0; unfold four two; rw [g0, g 1, g 2, show l.length + 2 + 1 = l.length + 3 from rfl, g 3]
  simp only [at', le4, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow]; omega
theorem fields {k a b c : Nat} (hk : k < 4294967296) (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296) :
    four (record k a b c) 0 = a ∧ (four (record k a b c) 4 = b ∧ (four (record k a b c) 8 = c ∧ four (record k a b c) 12 = k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := four_le [] (le4 b ++ le4 c ++ le4 k) a 0 rfl ha; simpa [record] using this
  · have := four_le (le4 a) (le4 c ++ le4 k) b 4 rfl hb; simpa [record] using this
  · have := four_le (le4 a ++ le4 b) (le4 k) c 8 rfl hc; simpa [record] using this
  · have := four_le (le4 a ++ le4 b ++ le4 c) [] k 12 rfl hk; simpa [record] using this
theorem first16 (k a b c r) : (record k a b c ++ r).take 16 = record k a b c ∧ (record k a b c ++ r).drop 16 = r := ⟨List.take_left' rfl, List.drop_left' rfl⟩
section
variable {wide high : Nat} {M M' : Mach} {r : List UInt8} {es : List Event}
theorem run_copy {a b c : Nat} (h : (a + c ≤ SIZE ∧ b + c ≤ SIZE) ∧ (a + c ≤ b ∨ b + c ≤ a)) (R : Runs wide high { M with mem := write M.mem b (look M.mem a c) } r es M') : Runs wide high M (record 1 a b c ++ r) es M' := by
  have e : SIZE = 33554432 := rfl; obtain ⟨f1, f2, f3, f4⟩ := fields (k := 1) (a := a) (b := b) (c := c) (by decide) (by omega) (by omega) (by omega)
  refine .go (M1 := { M with mem := write M.mem b (look M.mem a c) }) ?_ (by rw [(first16 ..).2]; exact R)
  rw [(first16 ..).1]; unfold obey; dsimp only; rw [f1, f2, f3, f4, if_neg (by rw [record_len]; decide), if_pos rfl, if_pos h]
theorem run_poke {a b c : Nat} (h : a + 8 ≤ SIZE) (hb : b < 4294967296) (hc : c < 4294967296) (R : Runs wide high { M with mem := write M.mem a (le4 b ++ le4 c) } r es M') : Runs wide high M (record 2 a b c ++ r) es M' := by
  have e : SIZE = 33554432 := rfl; obtain ⟨f1, _, _, f4⟩ := fields (k := 2) (a := a) (b := b) (c := c) (by decide) (by omega) hb hc
  refine .go (M1 := { M with mem := write M.mem a (le4 b ++ le4 c) }) ?_ (by rw [(first16 ..).2]; exact R)
  rw [(first16 ..).1]; unfold obey; dsimp only; rw [f1, f4, if_neg (by rw [record_len]; decide), if_neg (by decide), if_pos rfl, if_pos h]; rfl
theorem run_program {a b : Nat} (hb : b ≤ 1048576) (ha : a < 2) (short : (program a (look M.mem 0 b)).length ≤ 2097152) (R : Runs wide high { M with mem := write (write M.mem OUT (program a (look M.mem 0 b))) CELLS (le8 0 ++ le8 (program a (look M.mem 0 b)).length) } r es M') : Runs wide high M (record 3 a b 0 ++ r) es M' := by
  obtain ⟨f1, f2, _, f4⟩ := fields (k := 3) (a := a) (b := b) (c := 0) (by decide) (by omega) (by omega) (by decide)
  refine .go (M1 := { M with mem := write (write M.mem OUT (program a (look M.mem 0 b))) CELLS (le8 0 ++ le8 (program a (look M.mem 0 b)).length) }) ?_ (by rw [(first16 ..).2]; exact R)
  rw [(first16 ..).1]; unfold obey; dsimp only; rw [f1, f2, f4, if_neg (by rw [record_len]; decide), if_neg (by decide), if_neg (by decide), if_pos rfl, if_pos (by omega), if_neg (Nat.not_lt.2 short), if_neg (by omega)]
theorem run_next {b : Nat} (hb : b ≤ 1048576) (short : (Loop.m (look M.mem 0 b)).length ≤ 2097152) (ne : Loop.m (look M.mem 0 b) ≠ []) (R : Runs wide high M (Loop.m (look M.mem 0 b)) es M') : Runs wide high M (record 3 2 b 0 ++ r) es M' := by
  obtain ⟨f1, f2, _, f4⟩ := fields (k := 3) (a := 2) (b := b) (c := 0) (by decide) (by omega) (by omega) (by decide)
  refine .again (M1 := M) (r1 := Loop.m (look M.mem 0 b)) ?_ R
  rw [(first16 ..).1]; unfold obey; dsimp only; rw [f1, f2, f4, if_neg (by rw [record_len]; decide), if_neg (by decide), if_neg (by decide), if_pos rfl, if_pos (by omega), show program 2 = Loop.m from rfl, if_neg (Nat.not_lt.2 short), if_pos rfl, if_neg ne]
theorem run_draw {a b c z : Nat} (h : a + c * z ≤ SIZE ∧ (z ≤ wide ∧ b + c ≤ high)) (hz : z < 65536) (hb : b < 4294967296) (hc : c < 4294967296) (R : Runs wide high { M with screen := fun l => if b ≤ l ∧ l < b + c then look M.mem (a + (l - b) * z) z else M.screen l } r es M') :
    Runs wide high M (record (6 + 256 * z) a b c ++ r) es M' := by
  have e : SIZE = 33554432 := rfl; obtain ⟨f1, f2, f3, f4⟩ := fields (k := 6 + 256 * z) (a := a) (b := b) (c := c) (by omega) (by omega) hb hc
  refine .go (M1 := { M with screen := fun l => if b ≤ l ∧ l < b + c then look M.mem (a + (l - b) * z) z else M.screen l }) ?_ (by rw [(first16 ..).2]; exact R)
  rw [(first16 ..).1]; unfold obey; dsimp only; rw [f1, f2, f3, f4, if_neg (by rw [record_len]; decide), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (6 + 256 * z) / 256 = z by omega, if_pos ⟨by omega, h⟩]
theorem wait_is : obey wide high M (record 5 0 0 0) = .wait := by
  obtain ⟨_, _, _, f4⟩ := fields (k := 5) (a := 0) (b := 0) (c := 0) (by decide) (by decide) (by decide) (by decide)
  unfold obey; dsimp only; rw [f4, if_neg (by rw [record_len]; decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
theorem run_hear {e : Event} (R : Runs wide high (hear M e) r es M') : Runs wide high M (record 5 0 0 0 ++ r) (e :: es) M' := .hears (by rw [(first16 ..).1]; exact wait_is) (by rw [(first16 ..).2]; exact R)
theorem run_wait : Runs wide high M (record 5 0 0 0 ++ r) [] M := .waits (by rw [(first16 ..).1]; exact wait_is)
end

/-! ## The records that nano/desk.lean writes -/
theorem u_shr {a k : Nat} (h : a < BIG) (hk : k < 64) : u a >>> u k = u (a / 2 ^ k) := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_shiftRight, u_nat h, u_nat (Nat.lt_of_le_of_lt (Nat.div_le_self ..) h), u_nat (by unfold BIG; omega), Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
theorem w4_eq (x : List UInt8) (a : Nat) (o : List UInt8) (h : a < BIG) : Loop.w4 x (u a) o = o ++ le4 a := by
  have d : ∀ k, a / 2 ^ k < BIG := fun k => Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  unfold Loop.w4 le4; rw [show (8 : UInt64) = u 8 from rfl, show (16 : UInt64) = u 16 from rfl, show (24 : UInt64) = u 24 from rfl, u_shr h (by decide), u_shr h (by decide), u_shr h (by decide)]
  simp only [put, u_byte a h, u_byte _ (d _), List.append_assoc, List.cons_append, List.nil_append]
theorem rcd_eq (x : List UInt8) (k a b c : Nat) (o : List UInt8) (hk : k < BIG) (ha : a < BIG) (hb : b < BIG) (hc : c < BIG) : Loop.rcd x (u k) (u a) (u b) (u c) o = o ++ record k a b c := by
  unfold Loop.rcd record; rw [w4_eq x a o ha, w4_eq x b _ hb, w4_eq x c _ hc, w4_eq x k _ hk]; simp only [List.append_assoc]
/-- the pieces in which lines `y` to `e - 1` are drawn: the first line and how many -/
def pieces : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | n + 1, y, e => if y < e then (y, min (e - y) 100) :: pieces n (y + min (e - y) 100) e else []
/-- for one piece: say which lines, run `paint`, draw -/
def drawPiece (w t : Nat) (p : Nat × Nat) : List UInt8 := record 2 96 p.1 p.2 ++ record 3 1 t 0 ++ record (6 + 1024 * w) 2097152 p.1 p.2
theorem lines_eq (x : List UInt8) (w t : Nat) (hw : four x 64 = w) (ht : four x 524 = t) : ∀ n y e o, e < 4294967296 → y < 4294967296 → Loop.lines n x (u y) (u e) o = o ++ (pieces n y e).flatMap (drawPiece w t) := by
  have w' := four_lt x 64; have t' := four_lt x 524
  intro n; induction n with
  | zero => intro y e o _ _; simp [Loop.lines, pieces]
  | succ n ih =>
    intro y e o he hy; rw [Loop.lines, pieces]; simp only [u_lt (sb (show y < 2 ^ 62 by omega)) (sb (show e < 2 ^ 62 by omega))]; split
    · next h =>
      rw [show (100 : UInt64) = u 100 from rfl, u_sub (sb (by omega)) (by omega)]; simp only [u_lt (sb (show e - y < 2 ^ 62 by omega)) (show 100 < BIG by decide)]
      have m : (if e - y < 100 then u (e - y) else u 100) = u (min (e - y) 100) := by split <;> congr 1 <;> omega
      rw [m, u_add, show (64 : UInt64) = u 64 from rfl, show (524 : UInt64) = u 524 from rfl, l4_u x (by decide), l4_u x (by decide), hw, ht, show (6 : UInt64) = u 6 from rfl, show (1024 : UInt64) = u 1024 from rfl, show (0x200000 : UInt64) = u 2097152 from rfl, show (3 : UInt64) = u 3 from rfl, show (1 : UInt64) = u 1 from rfl, show (0 : UInt64) = u 0 from rfl, show (2 : UInt64) = u 2 from rfl, show (96 : UInt64) = u 96 from rfl, u_mul, u_add,
        rcd_eq x 2 96 _ _ _ (by decide) (by decide) (sb (by omega)) (sb (by omega)), rcd_eq x 3 1 _ 0 _ (by decide) (by decide) (sb (by omega)) (by decide), rcd_eq x _ _ _ _ _ (sb (by omega)) (by decide) (sb (by omega)) (sb (by omega)), ih _ _ _ he (by omega)]
      simp only [List.flatMap_cons, drawPiece, List.append_assoc]
    · simp
theorem pieces_in : ∀ n y e, ∀ p ∈ pieces n y e, y ≤ p.1 ∧ (p.1 + p.2 ≤ e ∧ p.2 ≤ 100) := by
  intro n; induction n with
  | zero => intro y e p h; cases h
  | succ n ih => intro y e p h; rw [pieces] at h; split at h
                 · rcases List.mem_cons.1 h with rfl | h
                   · dsimp only; omega
                   · have := ih _ _ p h; omega
                 · cases h
def covered (L : List (Nat × Nat)) (l : Nat) : Prop := ∃ p ∈ L, p.1 ≤ l ∧ l < p.1 + p.2
theorem pieces_all : ∀ n y e l, e - y ≤ 100 * n → y ≤ l → l < e → covered (pieces n y e) l := by
  intro n; induction n with
  | zero => intro y e l h1 h2 h3; omega
  | succ n ih =>
    intro y e l h1 h2 h3; rw [pieces, if_pos (by omega)]; by_cases c : l < y + min (e - y) 100
    · exact ⟨_, List.mem_cons_self .., h2, c⟩
    · obtain ⟨p, hp, q⟩ := ih (y + min (e - y) 100) e l (by omega) (by omega) h3; exact ⟨p, List.mem_cons_of_mem _ hp, q⟩
/-- after a tick: for each clock the lines of its digits -/
def tickPieces (kind : Nat → Nat) (g high : Nat) (rs : List Rect) (ps : List Pane) : List (Nat × Nat) :=
  (rs.zip ps).flatMap fun q => if kind q.2.what = 1 then pieces 9 (digitLines g high q.1.y q.1.h).1 (digitLines g high q.1.y q.1.h).2 else []
theorem digits_eq (x : List UInt8) (w t : Nat) (hw : four x 64 = w) (ht : four x 524 = t) (y h : Nat) (o : List UInt8) (hy : y < 65536) (hh : h < 65536) :
    Loop.digits x (u y) (u h) o = o ++ (pieces 9 (digitLines (at' x 529) (at' x (four x 512 + 1)) y h).1 (digitLines (at' x 529) (at' x (four x 512 + 1)) y h).2).flatMap (drawPiece w t) := by
  have g := at_lt x 529; have f := four_lt x 512; have k := at_lt x (four x 512 + 1)
  unfold Loop.digits digitLines; dsimp only
  rw [show (529 : UInt64) = u 529 from rfl, rd_u x (by decide), show (4 : UInt64) = u 4 from rfl, show (2 : UInt64) = u 2 from rfl, show (512 : UInt64) = u 512 from rfl, show (1 : UInt64) = u 1 from rfl, show (3 : UInt64) = u 3 from rfl, l4_u x (by decide), u_add, u_add, u_add, u_add (four x 512) 1, rd_u x (sb (by omega)), u_mul]
  simp only [u_lt (sb (show h < 2 ^ 62 by omega)) (sb (show at' x 529 + 4 + 2 < 2 ^ 62 by omega))]; split
  · simp [pieces]
  · rw [u_sub (sb (by omega)) (by omega), u_sub (sb (by omega)) (by omega), mid_eq x _ _ (by omega) (by omega), u_add]
    generalize hH : h - (at' x 529 + 4) - 2 = H; generalize hK : 3 * at' x (four x 512 + 1) = K
    have mm : middle K H < 65536 := by unfold middle; omega
    simp only [u_lt (sb (show K < 2 ^ 62 by omega)) (sb (show H < 2 ^ 62 by omega))]
    have m : (if K < H then u K else u H) = u (min K H) := by split <;> congr 1 <;> omega
    rw [m, u_add, lines_eq x w t hw ht _ _ _ _ (by omega) (by omega)]
theorem clocks_eq (x : List UInt8) (w t : Nat) (hw : four x 64 = w) (ht : four x 524 = t) (T : Tree) : ∀ n p r o, At x p T.bytes → T.nodes ≤ n → T.nodes ≤ 31 → p + 4 * T.nodes < 1000 → (∀ q ∈ T.panes, q.what < four x 520 ∧ (q.what < 256 ∧ q.pos < 65536)) → r.y + r.h < 65536 →
    Loop.clocks n x (u p) (u r.y) (u r.h) o = o ++ (tickPieces (filesOf x).kind (at' x 529) (at' x (four x 512 + 1)) (T.rects r) T.panes).flatMap (drawPiece w t) := by
  have two : ∀ (l q : Tree) (r1 r2 : Rect) (k : Nat → Nat) (g high : Nat), tickPieces k g high (l.rects r1 ++ q.rects r2) (l.panes ++ q.panes) = tickPieces k g high (l.rects r1) l.panes ++ tickPieces k g high (q.rects r2) q.panes := by
    intro l q r1 r2 k g high; unfold tickPieces; rw [List.zip_append (rects_count l r1), List.flatMap_append]
  induction T with
  | pane q =>
    intro n p r o h hn _ hp hs hr; cases n with
    | zero => simp [Tree.nodes] at hn
    | succ n =>
      have a := node_at (show At x p (node 0 q.what q.pos) from h) (by decide) (hs q (by simp [Tree.panes])).2.1 (hs q (by simp [Tree.panes])).2.2
      have qc := hs q (by simp [Tree.panes]); simp only [Tree.nodes] at hp; have b := four_lt x 516; have c := four_lt x (four x 516 + 20 * q.what)
      have K : (filesOf x).kind q.what = four x (four x 516 + 20 * q.what) := if_pos qc.1
      rw [Loop.clocks, rd_u x (sb (by omega)), a.1, if_pos (by decide)]; unfold kind
      rw [show (1 : UInt64) = u 1 from rfl, u_add, rd_u x (sb (by omega)), a.2.1, ent_eq x _ (by omega), l4_u x (small_big (by omega)), u_beq (sb (by omega)) (by decide)]; simp only [decide_eq_true_eq]
      unfold tickPieces; simp only [Tree.rects, Tree.panes, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil, K]
      split
      · exact digits_eq x w t hw ht r.y r.h o (by omega) (by omega)
      · simp
  | beside l q hl hq =>
    intro n p r o h hn h31 hp hs hr; simp only [Tree.nodes] at hn h31 hp; obtain ⟨a, b, c⟩ := halves_at h (by decide)
    cases n with
    | zero => omega
    | succ n =>
      rw [Loop.clocks, rd_u x (sb (by omega)), a, if_neg (by decide)]; simp only [show (4 : UInt64) = u 4 from rfl, u_add, skip_eq x l 31 _ b (by omega) (by omega)]
      rw [if_pos (by decide), hl n _ ⟨r.x, r.y, r.w / 2, r.h⟩ o b (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) hr, hq n _ ⟨r.x + r.w / 2, r.y, r.w - r.w / 2, r.h⟩ _ c (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) hr,
        Tree.rects, Tree.panes, two, List.flatMap_append, List.append_assoc]
  | above l q hl hq =>
    intro n p r o h hn h31 hp hs hr; simp only [Tree.nodes] at hn h31 hp; obtain ⟨a, b, c⟩ := halves_at h (by decide)
    cases n with
    | zero => omega
    | succ n =>
      rw [Loop.clocks, rd_u x (sb (by omega)), a, if_neg (by decide)]; simp only [show (4 : UInt64) = u 4 from rfl, show (2 : UInt64) = u 2 from rfl, u_add, skip_eq x l 31 _ b (by omega) (by omega)]
      rw [if_neg (by decide), u_div (sb (by omega)) (by decide), u_add, u_sub (sb (by omega)) (by omega), hl n _ ⟨r.x, r.y, r.w, r.h / 2⟩ o b (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) (by dsimp only; omega), hq n _ ⟨r.x, r.y + r.h / 2, r.w, r.h - r.h / 2⟩ _ c (by omega) (by omega) (by omega) (fun z hz => hs z (by simp [Tree.panes, hz])) (by dsimp only; omega),
        Tree.rects, Tree.panes, two, List.flatMap_append, List.append_assoc]
/-- the wait, `step`, and `desk` again -/
def waiting (t : Nat) : List UInt8 := record 5 0 0 0 ++ (record 1 18874368 0 56 ++ (record 3 0 t 0 ++ (record 1 2097152 128 160 ++ (record 1 18874368 0 16 ++ (record 3 2 t 0 ++ [])))))
theorem wait_eq (x : List UInt8) (t : Nat) (ht : four x 524 = t) (o : List UInt8) : Loop.wait x o = o ++ waiting t := by
  have t' := four_lt x 524; have ht' : t < BIG := sb (by omega)
  unfold Loop.wait waiting; rw [show (524 : UInt64) = u 524 from rfl, l4_u x (by decide), ht]
  have R := fun k a b c o hk ha hb hc => rcd_eq x k a b c o hk ha hb hc
  rw [show Loop.rcd x 5 0 0 0 o = _ from R 5 0 0 0 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd x 1 0x1200000 0 56 o = _ from fun o => R 1 18874368 0 56 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd x 3 0 (u t) 0 o = _ from fun o => R 3 0 t 0 o (by decide) (by decide) ht' (by decide),
    show ∀ o, Loop.rcd x 1 0x200000 128 160 o = _ from fun o => R 1 2097152 128 160 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd x 1 0x1200000 0 16 o = _ from fun o => R 1 18874368 0 16 o (by decide) (by decide) (by decide) (by decide), show ∀ o, Loop.rcd x 3 2 (u t) 0 o = _ from fun o => R 3 2 t 0 o (by decide) (by decide) ht' (by decide)]
  simp only [List.append_assoc, List.append_nil]
end Desk
