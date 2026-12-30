-- SPDX-License-Identifier: GPL-2.0-only
import Whole
/-! # `whole` speaks of something
Its assumptions can be met, and a session gets as far as the first wait for a key: shown by one small world, computed by the kernel. The screen has 47 times 16 points and letters of one point, the smallest that `drive` takes; there is one disk, with nothing but zeros on it. -/
namespace Speaks
open Base
def blank : Device := ⟨true, 512, 511, fun _ => List.replicate 512 0⟩
def small : Display := ⟨47, 16, 47, 1, 3008, 1, 1, List.replicate 95 1⟩
/-- the functions of our programs, by their numbers -/
def our (k : Nat) (x : List UInt8) : List UInt8 := if k = 0 then Step.m x else if k = 8 then Fat.m x else if k = 9 then Pixels.m x else if k = 10 then Dir.m x else if k = 11 then Path.m x else if k = 12 then Entries.m x else if k = 13 then Once.m x else if k = 14 then Tree.m x else if k = 15 then Drive.m x else if k = 16 then Swap.m x else if k = 17 then Tool.hex.m x else if k = 18 then Tool.sha256sum.m x else if k = 19 then Tool.strings.m x else if k = 20 then Tool.cmp.m x else if k = 21 then Tool.du.m x else if k = 22 then Tool.help.m x else Step.program k.toUInt8 x
/-- an output that is too long for nano is none -/
def says (k : Nat) (x : List UInt8) : Option (List UInt8) := if (our k x).length ≤ 2097152 then some (our k x) else none
def world : Outside := ⟨says, fun d _ n => if d = 0 then some (List.replicate n 0) else none, 1, 188, 16⟩
def info0 : List UInt8 := le4 47 ++ le4 16 ++ le4 47 ++ le4 1 ++ le4 3008 ++ le4 1 ++ List.replicate 8 0 ++ le4 1 ++ le4 512 ++ word 511
def font0 : List UInt8 := 1 :: 1 :: List.replicate 95 1
def w0 : Mem := write (write (fun _ => 0) INFO info0) FONT font0
theorem says_ok {k : Nat} {x l : List UInt8} (h : says k x = some l) : l = our k x ∧ l.length ≤ 2097152 := by
  unfold says at h; by_cases q : (our k x).length ≤ 2097152
  · rw [if_pos q] at h; cases h; exact ⟨rfl, q⟩
  · rw [if_neg q] at h; cases h
theorem world_says : world.program = says := rfl
theorem world_ours : Ours world := by
  have g : ∀ {k : Nat} {x l : List UInt8} {f : List UInt8 → List UInt8}, says k x = some l → our k x = f x → l = f x := fun h e => (says_ok h).1.trans e
  have y : ∀ (k : Nat) (x : List UInt8) (f : List UInt8 → List UInt8), our k x = f x → (f x).length ≤ 2097152 → says k x = some (f x) := fun k x f e h => by unfold says; rw [e, if_pos h]
  have z : ∀ (k : Nat) (x : List UInt8) (f : List UInt8 → List UInt8), our k x = f x → (f x).length ≤ 2097152 → world.program k x ≠ none := fun k x f e h => by rw [world_says, y k x f e h]; exact Option.some_ne_none _
  refine ⟨fun x _ => y 15 x Drive.m (by simp [our]) (Drive.Long.m_len x), fun p x l h => (says_ok h).2, fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]), fun x l h => g h (by simp [our]),
    fun x _ h => z 0 x Step.m (by simp [our]) h, fun x _ h => z 9 x Pixels.m (by simp [our]) h, fun x h => z 16 x Swap.m (by simp [our]) (Swap.Long.m_len x h), fun x _ => z 8 x Fat.m (by simp [our]) (Fat.Long.m_len x), fun x h => z 10 x Dir.m (by simp [our]) (Dir.Long.m_len x h),
    fun x h => z 11 x Path.m (by simp [our]) (Path.Long.m_len x h), fun x _ => z 13 x Once.m (by simp [our]) (Once.Long.m_len x), fun x _ => z 12 x Entries.m (by simp [our]) (Nat.le_trans (Entries.Long.m_len x) (by decide)), fun x h h2 => z 14 x Tree.m (by simp [our]) (Tree.Long.m_len x h h2), fun k x k1 k7 _ => ?_⟩
  have n1 := UInt8.le_iff_toNat_le.1 k1; have n7 := UInt8.le_iff_toNat_le.1 k7; simp only [UInt8.reduceToNat] at n1 n7
  have e : our (Step.place k) x = Step.program k x := by
    unfold Step.place; by_cases c : k < 8
    · have := UInt8.lt_iff_toNat_lt.1 c; simp only [UInt8.reduceToNat] at this
      rw [if_pos c]; unfold our; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
    · have : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at c ⊢; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [our, Step.program]
  show match says (Step.place k) x with | some l => _ | none => _
  cases h : says (Step.place k) x with
  | some l => exact (says_ok h).1.trans e
  | none =>
    unfold says at h; rw [e] at h; by_cases w : (Step.program k x).length ≤ 2097152
    · rw [if_pos w] at h; cases h
    · intro q; have := q.1; split at this <;> omega
theorem world_booted : Booted world small [blank] w0 := by
  have z : ∀ i, i < INFO ∨ INFO + 48 ≤ i → i < FONT ∨ FONT + 97 ≤ i → w0 i = 0 := fun i h h' => by
    unfold w0; rw [write_off _ _ _ _ (by rw [show font0.length = 97 from rfl]; omega), write_off _ _ _ _ (by rw [show info0.length = 48 from rfl]; omega)]
  refine ⟨by decide +kernel, by decide, by decide, fun i h => ?_, fun d h => ?_, by decide +kernel, by decide, fun i _ h1 h2 => z i (h1.imp id fun q => Nat.le_trans (by decide) q) (h2.imp id fun q => Nat.le_trans (by decide) q), fun d s n l h => ?_, fun i h l _ e => ?_, fun i h _ s n l e => ?_, rfl, rfl, rfl⟩
  · obtain rfl : i = 0 := by simpa using h
    exact (by decide +kernel : slice w0 (INFO + 32 + 16 * 0) 16 = le4 1 ++ le4 512 ++ word (UInt64.ofNat 511))
  · obtain rfl : d = blank := by simpa using h
    exact ⟨by decide, by decide, fun _ => by simp [blank]⟩
  · simp only [world] at h; split at h <;> cases h; simp
  · obtain rfl : i = 0 := by simpa using h
    simp only [world, if_true, Option.some.injEq] at e; subst e; simp [blank]
  · obtain rfl : i = 0 := by simpa using h
    simp only [world, if_true, Option.some.injEq] at e; subst e
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [List.range'_succ, List.flatMap_cons, ← ih (s + 1), Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate]; rfl
/-- what `step` is asked at the start, and `pixels` then, with what they answer; the rest is computed by `drive` and `path` -/
def ask0 : List UInt8 := [0, 0, 0, 0, 45, 16, 0, 5] ++ List.replicate 1510 0
def rows0 : List UInt8 := List.replicate 1411 0 ++ [3, 95, 2] ++ List.replicate 90 0
def ask9 : List UInt8 := [47, 1, 1, 0, 0, 0, 16] ++ List.replicate 95 1 ++ rows0
def dots : List UInt8 := (List.range 3008).map fun i => (Pixels.m ask9).getD i 0
def first : Step.St := ⟨45, 16, 0, 5, [], [], [], List.replicate 1504 0⟩
theorem ask_step : Step.m ask0 = [0, 0, 0, 5, 224] ++ rows0 ++ [45, 16] ++ List.replicate 1512 0 := by
  have S : Step.Small first := ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by rw [show first.grid.length = 1504 from List.length_replicate]; decide⟩
  obtain ⟨s, a, d, b, g, H, e⟩ := Step.here5 S (by decide) (by decide) rfl [] (by decide)
  have i : Step.input [] first = ask0 := by decide +kernel
  rw [← i, e, Step.show_eq S.fit H (by intro c h; cases h) (by decide) (by decide) (by rw [show first.grid.length = 1504 from List.length_replicate]; decide) rfl]
  exact (by decide +kernel : Step.output 0 first.view ⟨45, 16, 0, 0, [], [], [], first.grid.drop (first.grid.length - 16 * 94)⟩ = [0, 0, 0, 5, 224] ++ rows0 ++ [45, 16] ++ List.replicate 1512 0)
theorem flat_len {A B : Type} (f : A → List B) (k : Nat) (h : ∀ a, (f a).length = k) (l : List A) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem get_app (l r : List UInt8) (n : Nat) : (l ++ r).getD n 0 = if n < l.length then l.getD n 0 else r.getD (n - l.length) 0 := by
  split
  · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rename_i h; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]
theorem rows0_get (n : Nat) : rows0.getD n 0 = if n = 1411 then 3 else if n = 1412 then 95 else if n = 1413 then 2 else 0 := by
  have g : ∀ (k n : Nat), (List.replicate k (0 : UInt8)).getD n 0 = 0 := fun k n => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  unfold rows0; rw [get_app, get_app]; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, g]
  by_cases h1 : n < 1411
  · rw [if_pos (by omega), if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · by_cases h2 : n < 1414
    · have : n = 1411 ∨ n = 1412 ∨ n = 1413 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem rows0_len : rows0.length = 1504 := by unfold rows0; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
theorem rows0_grid : Grid small.look rows0 := by
  refine ⟨rows0_len.trans (by decide), fun i hi h => ?_⟩
  rw [rows0_get] at h ⊢
  have : i = 706 := by
    by_cases a : 2 * i + 1 = 1413
    · omega
    · rw [if_neg a] at h; by_cases b : 2 * i + 1 = 1411
      · rw [if_pos b] at h; exact absurd h (by decide)
      · rw [if_neg b, if_neg (by omega)] at h; exact absurd h (by decide)
  subst this; decide
/-- of the picture only its length matters here -/
theorem ask_len : (Pixels.m ask9).length = 3008 := by
  have e : Pixels.ask (small.look.c + 2) small.look.w small.look.h 0 16 small.look.font rows0 = ask9 := by decide +kernel
  have r := raw_eq small.look ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ rows0_grid 0 16 (by decide)
  rw [e] at r; rw [r]; unfold Look.raw
  rw [flat_len _ (47 * 4) fun y => by rw [flat_len _ 4 fun p => by simp [Pixels.bgr], List.length_range']; exact (by decide : small.look.cells * small.look.w.toNat * 4 = 47 * 4), List.length_range']
theorem as_map (l : List UInt8) (n : Nat) (h : l.length = n) : l = (List.range n).map fun i => l.getD i 0 := by
  subst h; refine List.ext_getElem (by simp) fun i i1 i2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i1]
theorem ask_pixels : Pixels.m ask9 = dots := as_map _ _ ask_len
/-! The same machine once more, only for the kernel: its memory in four regions, so that a read meets only what was written to its own region -/
structure Four where
  (a b c d : Mem)
def over (m : Mem) (p n : Nat) (f : Mem) : Mem := fun i => if p ≤ i ∧ i < p + n then f i else m i
namespace Four
variable (M : Four)
def all : Mem := fun i => if i < OUT then M.a i else if i < CELLS then M.b i else if i < INFO then M.c i else M.d i
def get (p n : Nat) : Mem := if p + n ≤ OUT then M.a else if OUT ≤ p ∧ p + n ≤ CELLS then M.b else if CELLS ≤ p ∧ p + n ≤ INFO then M.c else if INFO ≤ p then M.d else M.all
def put (p n : Nat) (f : Mem) : Four :=
  if p + n ≤ OUT then { M with a := over M.a p n f } else if OUT ≤ p ∧ p + n ≤ CELLS then { M with b := over M.b p n f } else if CELLS ≤ p ∧ p + n ≤ INFO then { M with c := over M.c p n f } else if INFO ≤ p then { M with d := over M.d p n f }
  else ⟨over M.a p n f, over M.b p n f, over M.c p n f, over M.d p n f⟩
theorem get_ok {p n i : Nat} (h : p ≤ i ∧ i < p + n) : M.get p n i = M.all i := by
  have e1 : OUT < CELLS := by decide
  have e2 : CELLS < INFO := by decide
  unfold get; split
  · unfold all; rw [if_pos (by omega)]
  · split
    · unfold all; rw [if_neg (by omega), if_pos (by omega)]
    · split
      · unfold all; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      · split
        · unfold all; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · rfl
theorem put_ok (p n : Nat) (f : Mem) : (M.put p n f).all = over M.all p n f := by
  have e1 : OUT < CELLS := by decide
  have e2 : CELLS < INFO := by decide
  funext i; unfold put
  by_cases h1 : p + n ≤ OUT
  · rw [if_pos h1]; unfold all over; dsimp only; by_cases q : p ≤ i ∧ i < p + n
    · simp only [if_pos q, if_pos (show i < OUT by omega)]
    · simp only [if_neg q]
  · rw [if_neg h1]; by_cases h2 : OUT ≤ p ∧ p + n ≤ CELLS
    · rw [if_pos h2]; unfold all over; dsimp only; by_cases q : p ≤ i ∧ i < p + n
      · simp only [if_pos q, if_neg (show ¬ i < OUT by omega), if_pos (show i < CELLS by omega)]
      · simp only [if_neg q]
    · rw [if_neg h2]; by_cases h3 : CELLS ≤ p ∧ p + n ≤ INFO
      · rw [if_pos h3]; unfold all over; dsimp only; by_cases q : p ≤ i ∧ i < p + n
        · simp only [if_pos q, if_neg (show ¬ i < OUT by omega), if_neg (show ¬ i < CELLS by omega), if_pos (show i < INFO by omega)]
        · simp only [if_neg q]
      · rw [if_neg h3]; by_cases h4 : INFO ≤ p
        · rw [if_pos h4]; unfold all over; dsimp only; by_cases q : p ≤ i ∧ i < p + n
          · simp only [if_pos q, if_neg (show ¬ i < OUT by omega), if_neg (show ¬ i < CELLS by omega), if_neg (show ¬ i < INFO by omega)]
          · simp only [if_neg q]
        · rw [if_neg h4]; unfold all over; dsimp only; by_cases q : p ≤ i ∧ i < p + n
          · simp only [if_pos q, ite_self]
          · simp only [if_neg q]
/-- the bytes `l`, `n` of them, given as a function -/
theorem put_list {p n : Nat} {l : List UInt8} {f : Mem} (h : l.length = n) (g : ∀ i, f i = l.getD i 0) : (M.put p n fun i => f (i - p)).all = write M.all p l := by
  subst h; rw [M.put_ok]; funext i; unfold over write; simp only [g]
theorem slice_ok (p n : Nat) : slice (M.get p n) p n = slice M.all p n := slice_congr fun i h1 h2 => M.get_ok ⟨h1, h2⟩
theorem copy_ok (a b c : Nat) : (M.put b c fun i => M.get a c (a + (i - b))).all = write M.all b (slice M.all a c) := by
  rw [M.put_ok]; funext i; unfold over write; rw [slice_len]; split
  · rename_i z; rw [slice_get _ _ _ _ (by omega)]; exact M.get_ok ⟨Nat.le_add_right _ _, by omega⟩
  · rfl
end Four
/-- a program's answer: the bytes; for the memory once more, how many and each by its place -/
structure Told where
  (l : List UInt8) (n : Nat) (f : Mem)
def Told.Ok (a : Told) : Prop := a.l.length = a.n ∧ ∀ i, a.f i = a.l.getD i 0
def told (l : List UInt8) : Told := ⟨l, l.length, fun i => l.getD i 0⟩
theorem told_ok (l : List UInt8) : (told l).Ok := ⟨rfl, fun _ => rfl⟩
/-- one record: what comes next; `none`: it waits for a key; nothing at all: it stops, or `T` does not know what a program gives -/
def act (T : Nat → List UInt8 → Option Told) (M : Four) (a b c k : Nat) (p : List UInt8) : Option (Option (Four × Option (List UInt8))) :=
  if k = 1 then if (a + c ≤ Base.size ∧ b + c ≤ Base.size) ∧ (a + c ≤ b ∨ b + c ≤ a) then some (some (M.put b c fun i => M.get a c (a + (i - b)), none)) else none
  else if k = 2 then if a + 8 ≤ Base.size then some (some (M.put a 8 fun i => p.getD (i - a) 0, none)) else none
  else if k = 3 then if b ≤ 1048576 ∧ a < 23 then (T a (slice (M.get 0 b) 0 b)).bind fun o =>
      if a = 15 then (match o.l with | [] => none | x :: l => some (some (M, some (x :: l))))
      else some (some (((M.put OUT o.n fun i => o.f (i - OUT)).put (CELLS + 8 * 0) 8 fun i => (eight 0).getD (i - (CELLS + 8 * 0)) 0).put (CELLS + 8 * 1) 8 fun i => (eight o.n).getD (i - (CELLS + 8 * 1)) 0, none)) else none
  else if k = 4 then if c ≤ 65536 ∧ a = 0 then some (some (M.put SEC c fun _ => 0, none)) else none
  else if k = 5 then some none
  else if k % 256 = 6 ∧ (a + c * (k / 256) ≤ Base.size ∧ k / 256 ≤ 188 ∧ b + c ≤ 16) then some (some (M, none)) else none
theorem eight_len (n : Nat) : (eight n).length = 8 := by simp [eight]
/-- `obey`, with its numbers outside -/
def obeyed (O : Outside) (s : State) (a b c k : Nat) (p : List UInt8) : Next :=
  if k = 1 then if (a + c ≤ Base.size ∧ b + c ≤ Base.size) ∧ (a + c ≤ b ∨ b + c ≤ a) then .go { s with mem := write s.mem b (slice s.mem a c) } else .stop
  else if k = 2 then if a + 8 ≤ Base.size then .go { s with mem := write s.mem a p } else .stop
  else if k = 3 then
    if b ≤ 1048576 ∧ a < 23 then
      if a = 15 then match O.program 15 (slice s.mem 0 b) with | some (x :: l) => .again s (x :: l) | _ => .stop
      else match O.program a (slice s.mem 0 b) with
        | none => .go { s with mem := cell (cell s.mem 0 1) 1 0 }
        | some l => .go { s with mem := cell (cell (write s.mem OUT l) 0 0) 1 l.length }
    else .stop
  else if k = 4 then
    if c ≤ 65536 ∧ a < O.devs then match O.fetch a b c with
      | none => .go { s with mem := cell s.mem 2 ((nat8 (slice s.mem (CELLS + 16) 8) + 1) % 2 ^ 64) }
      | some l => .go { s with mem := write s.mem SEC l }
    else .stop
  else if k = 5 then .key s
  else if k % 256 = 6 ∧ (a + c * (k / 256) ≤ Base.size ∧ k / 256 ≤ O.wide ∧ b + c ≤ O.high) then .go { s with drawn := (k / 256, b, slice s.mem a (c * (k / 256))) :: s.drawn }
  else .stop
theorem obeyed_ok (O : Outside) (s : State) (q : List UInt8) (h : q.length = 16) : obey O s q = obeyed O s (nat4 q 0) (nat4 q 4) (nat4 q 8) (nat4 q 12) ((q.drop 4).take 8) := by unfold obey; dsimp only; rw [if_neg (by omega)]; rfl
/-- `x` is what `z` says -/
def Same (M : Four) (d : List (Nat × Nat × List UInt8)) (x : Next) : Option (Four × Option (List UInt8)) → Prop
  | none => x = .key ⟨M.all, d⟩
  | some (M', none) => ∃ d', x = .go ⟨M'.all, d'⟩
  | some (M', some r) => x = .again ⟨M'.all, d⟩ r
/-- what `act` says is what `obey` does -/
theorem act_ok {T : Nat → List UInt8 → Option Told} (h : ∀ k x o, T k x = some o → says k x = some o.l ∧ o.Ok) {M : Four} {d : List (Nat × Nat × List UInt8)} {a b c k : Nat} {p : List UInt8} (hq : p.length = 8) {z : Option (Four × Option (List UInt8))} (e : act T M a b c k p = some z) : Same M d (obeyed world ⟨M.all, d⟩ a b c k p) z := by
  unfold act at e; unfold obeyed
  by_cases k1 : k = 1
  · rw [if_pos k1] at e ⊢; split at e
    · rename_i y; cases e; rw [if_pos y]; exact ⟨d, by rw [M.copy_ok]⟩
    · cases e
  rw [if_neg k1] at e ⊢; by_cases k2 : k = 2
  · rw [if_pos k2] at e ⊢; split at e
    · rename_i y; cases e; rw [if_pos y]; exact ⟨d, by rw [M.put_list hq (f := fun i => p.getD i 0) fun _ => rfl]⟩
    · cases e
  rw [if_neg k2] at e ⊢; by_cases k3 : k = 3
  · rw [if_pos k3] at e ⊢; split at e
    · rename_i y; rw [if_pos y]; replace e := Option.bind_eq_some_iff.1 e; obtain ⟨o, t, e⟩ := e; rw [M.slice_ok] at t; obtain ⟨u, v1, v2⟩ := h _ _ _ t
      by_cases a5 : a = 15
      · rw [if_pos a5] at e; rw [if_pos a5, ← a5, world_says]; dsimp only; rw [u]
        cases w : o.l with
        | nil => rw [w] at e; cases e
        | cons x l => rw [w] at e; cases e; rfl
      · rw [if_neg a5] at e; cases e; rw [if_neg a5, world_says]; dsimp only; rw [u]
        refine ⟨d, ?_⟩; rw [Four.put_list _ (eight_len _) (f := fun i => (eight o.n).getD i 0) fun _ => rfl, Four.put_list _ (eight_len _) (f := fun i => (eight 0).getD i 0) fun _ => rfl, Four.put_list _ v1 v2, ← v1]; rfl
    · cases e
  rw [if_neg k3] at e ⊢; by_cases k4 : k = 4
  · rw [if_pos k4] at e ⊢; split at e
    · rename_i y; cases e; rw [if_pos ⟨y.1, by rw [y.2]; decide⟩, y.2, show world.fetch 0 b c = some (List.replicate c 0) from rfl]
      refine ⟨d, ?_⟩; rw [M.put_list (f := fun _ => 0) (l := List.replicate c 0) (by simp) fun i => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl]
    · cases e
  rw [if_neg k4] at e ⊢; by_cases k5 : k = 5
  · rw [if_pos k5] at e ⊢; cases e; rfl
  · rw [if_neg k5] at e ⊢; split at e
    · rename_i y; cases e; refine ⟨_, if_pos y⟩
    · cases e
def plays (T : Nat → List UInt8 → Option Told) : Nat → Four → List UInt8 → Bool
  | 0, _, _ => false
  | n + 1, M, r => decide (16 ≤ r.length) && match act T M (nat4 r 0) (nat4 r 4) (nat4 r 8) (nat4 r 12) ((r.drop 4).take 8) with
    | none => false
    | some none => true
    | some (some (M, none)) => plays T n M (r.drop 16)
    | some (some (M, some r)) => plays T n M r
theorem plays_ok {T : Nat → List UInt8 → Option Told} (h : ∀ k x o, T k x = some o → says k x = some o.l ∧ o.Ok) : ∀ n M d r, plays T n M r = true → (obeys world n ⟨M.all, d⟩ r).isSome := by
  intro n; induction n with
  | zero => intro M d r e; cases e
  | succ n ih =>
    intro M d r e; rw [plays, Bool.and_eq_true] at e; obtain ⟨l, e⟩ := e; replace l := of_decide_eq_true l
    have g : ∀ i, i + 4 ≤ 16 → nat4 (r.take 16) i = nat4 r i := fun i hi => by
      have u : ∀ j < 16, (r.take 16).getD j 0 = r.getD j 0 := fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
      unfold nat4; rw [u _ (by omega), u _ (by omega), u _ (by omega), u _ (by omega)]
    have p : ((r.take 16).drop 4).take 8 = (r.drop 4).take 8 := by rw [List.drop_take, List.take_take]; rfl
    cases w : act T M (nat4 r 0) (nat4 r 4) (nat4 r 8) (nat4 r 12) ((r.drop 4).take 8) with
    | none => rw [w] at e; cases e
    | some z =>
      rw [w] at e
      have A := act_ok h (M := M) (d := d) (p := (r.drop 4).take 8) (by rw [List.length_take, List.length_drop]; omega) w
      rw [← g 0 (by decide), ← g 4 (by decide), ← g 8 (by decide), ← g 12 (by decide), ← p, ← obeyed_ok _ _ _ (by rw [List.length_take]; omega)] at A
      rw [obeys]; match z, A, e with
      | none, A, _ => rw [show obey world ⟨M.all, d⟩ (r.take 16) = _ from A]; rfl
      | some (M', none), ⟨d', A⟩, e => rw [A]; exact ih _ _ _ e
      | some (M', some r'), A, e => rw [show obey world ⟨M.all, d⟩ (r.take 16) = _ from A]; exact ih _ _ _ e
def start0 : Four := ⟨fun _ => 0, fun _ => 0, fun _ => 0, w0⟩
theorem start0_ok : start0.all = w0 := by
  have e1 : OUT < INFO := by decide
  have e2 : CELLS < INFO := by decide
  have e3 : INFO < FONT := by decide
  have z : ∀ i, i < INFO → w0 i = 0 := fun i h => by unfold w0; rw [write_off _ _ _ _ (by omega), write_off _ _ _ _ (by omega)]
  funext i; unfold Four.all start0; dsimp only
  by_cases h : i < INFO
  · rw [z i h]; simp only [ite_self]
  · rw [if_neg (by omega), if_neg (by omega), if_neg h]
def rows0f (n : Nat) : UInt8 := if n = 1411 then 3 else if n = 1412 then 95 else if n = 1413 then 2 else 0
def back0 : List UInt8 := [0, 0, 0, 5, 224] ++ rows0 ++ [45, 16] ++ List.replicate 1512 0
def back0f (n : Nat) : UInt8 := if n = 3 then 5 else if n = 4 then 224 else if n = 1509 then 45 else if n = 1510 then 16 else if n < 5 then 0 else rows0f (n - 5)
theorem back0_ok : (⟨back0, 3023, back0f⟩ : Told).Ok := by
  refine ⟨by unfold back0; simp only [List.length_append, rows0_len, List.length_replicate, List.length_cons, List.length_nil], fun n => ?_⟩
  have g : ∀ (k n : Nat), (List.replicate k (0 : UInt8)).getD n 0 = 0 := fun k n => by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  show back0f n = back0.getD n 0
  by_cases h1 : n < 5
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold back0; rw [get_app, get_app, get_app]; simp only [List.length_append, rows0_len, List.length_cons, List.length_nil, g]
  unfold back0f
  rw [if_neg (by omega), if_neg (by omega)]; by_cases h2 : n < 1509
  · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_pos (by omega), if_pos (by omega), if_neg (by omega)]; exact (rows0_get _).symm
  · by_cases h3 : n < 1511
    · have : n = 1509 ∨ n = 1510 := by omega
      rcases this with rfl | rfl <;> rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg (by omega)]; unfold rows0f; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
/-- what the four programs that run here give; of `step` and `pixels` for one input only -/
def table (k : Nat) (x : List UInt8) : Option Told :=
  if k = 15 then (if (Drive.m x).length ≤ 2097152 then some (told (Drive.m x)) else none) else if k = 11 then (if (Path.m x).length ≤ 2097152 then some (told (Path.m x)) else none) else
  if k = 0 ∧ x = ask0 then some ⟨back0, 3023, back0f⟩ else if k = 9 ∧ x = ask9 then some ⟨Pixels.m ask9, 3008, fun i => (Pixels.m ask9).getD i 0⟩ else none
theorem played : plays table 65 start0 begin1 = true := by decide +kernel
theorem our_step (x : List UInt8) : our 0 x = Step.m x := by simp [our]
theorem our_pixels (x : List UInt8) : our 9 x = Pixels.m x := by simp [our]
theorem says_it {k n : Nat} {x l : List UInt8} (e : our k x = l) (h : l.length = n) (b : n ≤ 2097152) : says k x = some l := by subst e; unfold says; rw [if_pos (by omega)]
theorem told_n {l : List UInt8} {n : Nat} (h : l.length = n) : (⟨l, n, fun i => l.getD i 0⟩ : Told).Ok := ⟨h, fun _ => rfl⟩
theorem table_ok (k : Nat) (x : List UInt8) (o : Told) (h : table k x = some o) : says k x = some o.l ∧ o.Ok := by
  have s : ∀ l, our k x = l → l.length ≤ 2097152 → says k x = some l := fun l e h => by subst e; unfold says; rw [if_pos h]
  unfold table at h; split at h
  · rename_i q; subst q; split at h
    · rename_i z; cases h; exact ⟨s _ (by simp [our, told]) z, told_ok _⟩
    · cases h
  · split at h
    · rename_i q; subst q; split at h
      · rename_i z; cases h; exact ⟨s _ (by simp [our, told]) z, told_ok _⟩
      · cases h
    · split at h
      · rename_i q; obtain ⟨rfl, rfl⟩ := q; cases h
        exact ⟨s _ ((our_step _).trans ask_step) (by rw [back0_ok.1]; decide), back0_ok⟩
      · split at h
        · rename_i q; obtain ⟨q1, q2⟩ := q; have h := Option.some.inj h; rw [q1, q2, ← h]
          exact ⟨says_it (our_pixels _) ask_len (by decide), told_n ask_len⟩
        · cases h
/-- **the session gets to the first wait for a key** -/
theorem first_wait : (runs world 65 (⟨w0, []⟩, begin1) []).isSome := by
  have := plays_ok table_ok 65 start0 [] begin1 played
  rw [start0_ok] at this; exact this
/-- **the assumptions of `whole` can be met**, all at once, with a session that waits for a key: so `whole` speaks of something -/
theorem speaks : ∃ O S devs w n out, Ours O ∧ Booted O S devs w ∧ total n [] < 2 ^ 55 ∧ runs O n (⟨w, []⟩, begin1) [] = some out := by
  obtain ⟨out, h⟩ := Option.isSome_iff_exists.1 first_wait
  exact ⟨world, small, [blank], w0, 65, out, world_ours, world_booted, by decide, h⟩
end Speaks
