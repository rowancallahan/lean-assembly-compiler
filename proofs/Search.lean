-- SPDX-License-Identifier: GPL-2.0-only
import File
/-! # What `drive` finds at a path, as a function; and that it finds it -/
namespace Base
open Volumes (Volume)
/-- enough rounds: a question of more than 1 MiB is not asked, and each round makes it 516 bytes longer. (Irreducible, so that nobody counts it down.) -/
@[irreducible] def FUEL : Nat := 3000
theorem fuel_is : FUEL = 3000 := by unfold FUEL; rfl
/-- at a path: nothing, or it could not be read; more than 900000 bytes; or this -/
inductive Found where | no | big | yes (t : Text)
section
variable (O : Outside) (M : Machine) (lim : UInt64) (v : Nat)
/-- numbers of 4 bytes, the high one first -/
def numbers : List UInt8 → List UInt64
  | a :: b :: c :: d :: t => (a.toUInt64 * 16777216 + b.toUInt64 * 65536 + c.toUInt64 * 256 + d.toUInt64) :: numbers t
  | _ => []
/-- what an answer of `dir` or `fat` leads to -/
def ended (dir : Bool) (c : UInt64) (l : List UInt8) : Found × UInt64 :=
  if dir then (if 1048577 < l.length then (.no, c) else (.yes (Entries.m (l.drop 1)), c)) else
  let s := num (l.drop 1)
  let z := (l.getD 1 0).toUInt64 * 512
  if l.length < 6 ∨ z = 0 ∨ UInt64.ofNat l.length ≠ 6 + (s + z - 1) / z * 4 then (.no, c) else if 900000 < s.toNat then (.big, c) else
  if bringsAll O (M.dev v) z.toNat (numbers (l.drop 6)) then (.yes ((brought O (M.dev v) z.toNat (numbers (l.drop 6))).take s.toNat), c) else (.no, c + 100000000)
/-- the question about the first names of a path -/
def asking (l : List (List UInt8)) : List UInt8 := l.length.toUInt8 :: l.flatten
/-- is each name there exactly once? From name `i` on, `j` names -/
def checks (l : List (List UInt8)) : Nat → Nat → UInt64 → Cache → Bool × UInt64 × Cache
  | 0, _, c, C => (true, c, C)
  | j + 1, i, c, C => match rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 c C with
    | (none, c, C) => (false, c, C)
    | (some es, c, C) => if 1048576 < es.length + 10 then (false, c, C) else if Once.m (l.getD i [] ++ es.drop 1) = [1] then checks l j (i + 1) c C else (false, c, C)
def search (dir : Bool) (l : List (List UInt8)) (c : UInt64) (C : Cache) : Found × UInt64 × Cache :=
  match checks O M lim v l l.length 0 c C with
  | (false, c, C) => (.no, c, C)
  | (true, c, C) => match rounds O M lim v (if dir then 10 else 8) FUEL (asking l) 0 0 c C with
    | (none, c, C) => (.no, c, C)
    | (some a, c, C) => ((ended O M v dir c a).1, (ended O M v dir c a).2, C)
end
/-- an answer after some rounds is one of the program, and it starts with 2 -/
theorem rounds_got {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {p : UInt64} (f : Nat) : ∀ {q k t c C a c' C'}, rounds O M lim v p f q k t c C = (some a, c', C') → ∃ q, says p q = a ∧ a.getD 0 0 = 2 := by
  induction f with
  | zero => intro q k t c C a c' C' h; unfold rounds at h; exact absurd (congrArg Prod.fst h) (by simp)
  | succ f ih =>
    intro q k t c C a c' C' h; unfold rounds at h; split at h
    · exact absurd (congrArg Prod.fst h) (by simp)
    dsimp only at h; split at h
    · exact absurd (congrArg Prod.fst h) (by simp)
    split at h
    · rename_i z; have := congrArg Prod.fst h; simp only [Option.some.injEq] at this; subst this; exact ⟨q, rfl, z⟩
    split at h
    · exact ih h
    split at h
    · exact ih h
    · exact absurd (congrArg Prod.fst h) (by simp)
/-- the cells that stay as they are while a path is looked at -/
def still : List Nat := [5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 19, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 36, 37, 41]
/-- the same for the memory: `t` is the place for the answer -/
def Past (t : Nat) (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop :=
  (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → i < CACHE → i < t ∨ t + 1048576 ≤ i → w' i = w i) ∧ ∀ i ∈ still, c' i = c i
theorem Past.trans {t a b c d e f} (h : Past t a b c d) (h' : Past t c d e f) : Past t a b e f := ⟨fun i h1 h2 h3 h4 h5 h6 => (h'.1 i h1 h2 h3 h4 h5 h6).trans (h.1 i h1 h2 h3 h4 h5 h6), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem still_calm : ∀ i ∈ still, i ∈ calm := by decide
theorem Within.past {w c w' c'} (h : Within w c w' c') (t : Nat) : Past t w c w' c' := ⟨fun i h1 h2 h3 h4 h5 _ => h.1 i h1 h2 h3 h4 h5, fun i hi => h.2 i (List.mem_cons_of_mem _ (still_calm i hi))⟩
def SeesStill (x : List UInt8) (c : Cells) : Prop := ∀ i : UInt64, i.toNat ∈ eyes → Drive.g x i = c i.toNat
theorem Sees.still {x c} (h : Sees x c) : SeesStill x c := h
/-- the look at a path has ended -/
def Ended (O : Outside) (L : Look) (M : Machine) (st : List UInt8) (cmd lim : UInt64) (v : Nat) (n : Int) (out : Option (State × List UInt8)) (t : Nat) (s : State) (c : Cells) (r : Found × UInt64 × Cache) : Prop :=
  ∃ m ≤ n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Reads L M s.drawn st cmd lim v r.2.2 s2.mem c2 ∧ Past t s.mem c s2.mem c2 ∧ SeesStill x c2 ∧ match r.1 with
    | .no => Comes O m s2 (Drive.fail x r.2.1 []) out
    | .big => (c2 10 = r.2.1 ∧ Drive.g x 10 = r.2.1) ∧ Comes O m s2 (Drive.big x []) out
    | .yes a => (c2 10 = r.2.1 ∧ Drive.g x 10 = r.2.1) ∧ if (c 13).toNat < a.length then Comes O m s2 (Drive.big x []) out else slice s2.mem t a.length = a ∧ Comes O m s2 (Drive.found x (UInt64.ofNat a.length) []) out
theorem Ended.via {O L M st cmd lim v n out t s c r n' s' c'} (h : Ended O L M st cmd lim v n' out t s' c' r) (hn : n' ≤ n) (hd : s'.drawn = s.drawn) (W : Past t s.mem c s'.mem c') : Ended O L M st cmd lim v n out t s c r := by
  obtain ⟨m, hm, s2, c2, x, h1, h2, h3, h4, h5, h6⟩ := h; rw [hd] at h1 h3; refine ⟨m, by omega, s2, c2, x, h1, h2, h3, W.trans h4, h5, ?_⟩
  rw [W.2 13 (by decide)] at h6; exact h6
/-- `drive` looks at an answer that begins with 2 -/
def answers (c : Cells) (x : List UInt8) : List UInt8 :=
  if c 18 < c 19 then (if 1048576 < c 1 + 10 then Drive.fail x (c 10) [] else Drive.nxt x 14 0x200000 8 (Drive.run x 13 (c 1 + 10) (Drive.cp x (0x200000 + 1) 11 (c 1 - 1) (Drive.cp x (0x1311000 + 1 + 11 * c 18) 0 11 [])))) else
  if c 17 = 1 then (if 1048577 < c 1 then Drive.fail x (c 10) [] else Drive.nxt x 15 0 0 (Drive.run x 12 (c 1 - 1) (Drive.cp x (0x200000 + 1) 0 (c 1 - 1) []))) else
  if (decide (c 1 < 6) || rd x 385 * 512 == 0 || c 1 != 6 + (Drive.b4 x 386 + rd x 385 * 512 - 1) / (rd x 385 * 512) * 4) = true then Drive.fail x (c 10) [] else if 900000 < Drive.b4 x 386 then Drive.big x [] else Drive.nxt x 16 0x200000 (c 1) (Drive.ce x 46 (Drive.b4 x 386) [])
theorem got_two {O n s c out l} (hr : Goes O n out s c (slice s.mem OUT 8)) (h4 : c 4 = 12) (h0 : c 0 = 0) (h1 : (c 1).toNat = l.length) (ho : slice s.mem OUT l.length = l) (hl : l.length ≠ 0) (h2 : l.getD 0 0 = 2) :
    Comes O n s (answers c (seen c (slice s.mem OUT 8))) out := by
  obtain ⟨H, hr⟩ := hr
  rw [m_got _ _ h4] at hr; unfold Drive.got at hr; dsimp only at hr
  have b0 : (slice s.mem OUT 8).getD 0 0 = 2 := by rw [slice_get _ _ _ _ (by decide), ← slice_get s.mem OUT l.length 0 (by omega), ho, h2]
  rw [g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide), g_seen _ _ 10 (by decide), g_seen _ _ 17 (by decide), g_seen _ _ 18 (by decide), g_seen _ _ 19 (by decide), rd_view c _ 384 0 rfl, b0, oUT_eq, nAM_eq] at hr
  simp only [show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, show UInt64.toNat 10 = 10 from rfl, show UInt64.toNat 17 = 17 from rfl, show UInt64.toNat 18 = 18 from rfl, show UInt64.toNat 19 = 19 from rfl, h0] at hr
  have l1 : c 1 ≠ 0 := fun z => hl (by rw [← h1, z]; rfl)
  rw [if_neg (by simp [l1]), if_neg (by decide)] at hr
  unfold answers; simp only [beq_iff_eq] at hr ⊢; exact hr
theorem m_listed (c : Cells) (v : List UInt8) (h : c 4 = 15) : Drive.m (seen c v) = (if Drive.g (seen c v) 0 != 0 then Drive.fail (seen c v) (Drive.g (seen c v) 10) [] else if Drive.g (seen c v) 13 < Drive.g (seen c v) 1 then Drive.big (seen c v) [] else
    Drive.found (seen c v) (Drive.g (seen c v) 1) (Drive.cp (seen c v) (Drive.oUT (seen c v)) (Drive.g (seen c v) 14) (Drive.g (seen c v) 1) [])) := by phase h
theorem m_file (c : Cells) (v : List UInt8) (h : c 4 = 16) : Drive.m (seen c v) = Drive.nxt (seen c v) 17 0 0 (Drive.file 2100 (seen c v) 390 (len (seen c v)) 0 (rd (seen c v) 385 * 512) (Drive.ce (seen c v) 2 0 [])) := by phase h
theorem m_filed (c : Cells) (v : List UInt8) (h : c 4 = 17) : Drive.m (seen c v) = (if Drive.g (seen c v) 2 != 0 then Drive.fail (seen c v) (Drive.g (seen c v) 10 + 100000000) [] else if Drive.g (seen c v) 13 < Drive.g (seen c v) 46 then Drive.big (seen c v) [] else Drive.found (seen c v) (Drive.g (seen c v) 46) []) := by phase h
/-- where the answer goes: behind the places that must stay -/
structure Place (t : Nat) : Prop where
  low : EV ≤ t
  high : t + 1048576 ≤ CACHE
theorem Place.nums {t} (h : Place t) : 22020096 ≤ t ∧ t + 1048576 ≤ 29360128 := ⟨h.low, h.high⟩
theorem Past.quiet {t w c w' c'} (ht : Place t) (h : Past t w c w' c') : Quiet w c w' c' := by
  have a := ht.nums
  exact ⟨fun i hi => h.1 i (by simp only [HED, FONT] at hi; omega) (by simp only [HED, FONT, CELLS] at *; omega) (by simp only [HED, FONT, SEC] at *; omega) (by simp only [SEC, EV, QUE] at *; omega) (by simp only [SEC, EV, CACHE] at *; omega) (.inl (by simp only [SEC, EV] at *; omega)), fun i hi => h.2 i (by revert i; decide)⟩
theorem Reads.past {L M d st cmd lim v C w c w' c' t} (K : L.Ok) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (h : Reads L M d st cmd lim v C w c) (W : Past t w c w' c') (e : ∀ i, CACHE ≤ i → i < CACHE + 4194304 → w' i = w i) : Reads L M d st cmd lim v C w' c' := by
  have q := W.quiet ht; have hr := h.room
  refine ⟨h.fixed.stay K hv q, by rw [W.2 7 (by decide)]; exact h.long, h.room, ?_, by rw [W.2 9 (by decide)]; exact h.nine, by rw [W.2 11 (by decide)]; exact h.most, by rw [W.2 16 (by decide)]; exact h.vol, by rw [W.2 25 (by decide)]; exact h.dev, by rw [W.2 24 (by decide)]; exact h.ends, h.rel.stay e⟩
  rw [slice_congr (w := w) fun i i1 i2 => q.1 i (.inr (by simp only [ST, FONT, EV] at *; omega))]; exact h.state
theorem seesStill (c c' : Cells) (v : List UInt8) (h : ∀ i ∈ still, c' i = c i) : SeesStill (seen c v) c' := fun i hi => by
  rw [g_seen _ _ _ (by have : ∀ j ∈ eyes, j < 48 := (by decide); exact this _ hi), h _ (by have : ∀ j ∈ eyes, j ∈ still := (by decide); exact this _ hi)]
theorem g3' {w w' : Mem} (h : Keep w w') (n : Nat) (hn : n ≤ 2097152) : slice w' OUT n = slice w OUT n := h _ _ (by decide) (.inl (by simp only [OUT, CELLS]; omega))
/-- **a directory**: `list` makes a text of the entries -/
theorem listed_ok {O L M st cmd lim v n out s c x ca t l C} (K : L.Ok) (R : Ours O) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (H : Holds s.mem c) (Rd : Reads L M s.drawn st cmd lim v C s.mem c) (S : SeesStill x c) (h10 : c 10 = ca) (h14 : (c 14).toNat = t) (h13 : (c 13).toNat ≤ 1048576)
    (h1 : (c 1).toNat = l.length) (ho : slice s.mem OUT l.length = l) (hl : l.length ≠ 0) (hl2 : ¬1048577 < l.length) (hr : Comes O n s (Drive.nxt x 15 0 0 (Drive.run x 12 (c 1 - 1) (Drive.cp x (0x200000 + 1) 0 (c 1 - 1) []))) out) :
    Ended O L M st cmd lim v n out t s c ((match O.program 12 (l.drop 1) with | none => (.no, ca) | some t => (.yes t, ca) : Found × UInt64).1, (match O.program 12 (l.drop 1) with | none => (.no, ca) | some t => (.yes t, ca) : Found × UInt64).2, C) := by
  have tn := ht.nums
  rw [nxt_app, cp_0, run_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have l0 : low 0 = 0 := rfl
  have l12 : low 12 = 12 := rfl
  have lO : low (0x200000 + 1) = OUT + 1 := rfl
  have n1 : (c 1 - 1).toNat = (l.drop 1).length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1]; simp; omega)), h1, List.length_drop]; rfl
  have dl : (l.drop 1).length = l.length - 1 := List.length_drop
  have ln : low (c 1 - 1) = (l.drop 1).length := by rw [low_of _ (by omega), n1]
  have so : slice s.mem (OUT + 1) (l.drop 1).length = l.drop 1 := by rw [dl, ← slice_drop _ _ _ _ (by omega), ho]
  have ef : effect O (s.mem, c) [.cp (0x200000 + 1) 0 (c 1 - 1), .prog 12 (c 1 - 1)] = (after (write s.mem 0 (l.drop 1)) (O.program 12 (l.drop 1)), ran c (O.program 12 (l.drop 1))) := by
    rw [act2, Act.on, Act.on, lO, l0, l12, ln, so]; dsimp only; rw [show slice (write s.mem 0 (l.drop 1)) 0 (l.drop 1).length = l.drop 1 from slice_write ..]
  obtain ⟨m, hm, s1, r1, r3, r4⟩ := run_part (d := s.drawn) R [.cp (0x200000 + 1) 0 (c 1 - 1), .prog 12 (c 1 - 1)] H ⟨⟨.inr (by rw [l0, ln]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, l0, ln]; simp only [OUT, size] at *; omega⟩, ⟨by show low 12 ≠ 15 ∧ low 12 < MANY; rw [l12]; decide, by show low _ ≤ _; rw [ln]; omega⟩, trivial⟩ x 15 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) hr
  have r4 : s1.drawn = s.drawn := r4
  rw [ef] at r1 r3; dsimp only at r1 r3
  have sh := R.short 12 (l.drop 1)
  obtain ⟨-, a2, a3⟩ := after_holds (H.other 0 (l.drop 1) (.inr (by simp only [CELLS]; omega))) (O.program 12 (l.drop 1)) sh
  generalize O.program 12 (l.drop 1) = res at *
  have X : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by rw [r3.at i (by omega) i2, a2.at i i1 i2, write_off _ _ _ _ (by omega)]
  have rc : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → set (ran c res) 4 15 j = c j := fun j j0 j1 j4 => by
    rw [set_other _ _ _ _ j4]; cases res <;> (rw [ran, set_other _ _ _ _ j1, set_other _ _ _ _ j0])
  have W : Past t s.mem c s1.mem (set (ran c res) 4 15) := ⟨fun i i1 i2 _ _ _ _ => X i i1 i2, fun i hi => rc i (fun z => by subst z; exact absurd hi (by decide)) (fun z => by subst z; exact absurd hi (by decide)) (fun z => by subst z; exact absurd hi (by decide))⟩
  have Rd1 : Reads L M s.drawn st cmd lim v C s1.mem (set (ran c res) 4 15) := Rd.past K hv ht W fun i i1 _ => X i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega))
  generalize slice (after (write s.mem 0 (l.drop 1)) res) (UInt64.toNat 0) (UInt64.toNat 0) = vw at r1
  obtain ⟨H1, g1⟩ := r1
  rw [m_listed _ _ (set_same ..)] at g1
  simp only [g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide), g_seen _ _ 10 (by decide), g_seen _ _ 13 (by decide), g_seen _ _ 14 (by decide), show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, show UInt64.toNat 10 = 10 from rfl, show UInt64.toNat 13 = 13 from rfl, show UInt64.toNat 14 = 14 from rfl,
    rc 10 (by decide) (by decide) (by decide), rc 13 (by decide) (by decide) (by decide), rc 14 (by decide) (by decide) (by decide), h10, set_other _ 4 0 _ (show 0 ≠ 4 by decide), set_other _ 4 1 _ (show 1 ≠ 4 by decide), oUT_eq] at g1
  have Sx := seesStill (set (ran c res) 4 15) (set (ran c res) 4 15) vw (fun _ _ => rfl)
  cases res with
  | none =>
    simp only [ran, set_same, set_other _ 1 0 _ (show 0 ≠ 1 by decide)] at g1
    rw [if_pos (by decide)] at g1
    exact ⟨m, Int.le_of_lt hm, s1, _, _, r4, H1, Rd1, W, Sx, g1⟩
  | some a =>
    have al := sh a rfl
    have an : (UInt64.ofNat a.length).toNat = a.length := by simp; omega
    simp only [ran, set_same, set_other _ 1 0 _ (show 0 ≠ 1 by decide)] at g1
    rw [if_neg (by decide)] at g1
    by_cases big : (c 13).toNat < a.length
    · rw [if_pos (by rw [lt64, an]; exact big)] at g1
      refine ⟨m, Int.le_of_lt hm, s1, _, _, r4, H1, Rd1, W, Sx, ⟨(rc 10 (by decide) (by decide) (by decide)).trans h10, (g_seen _ _ 10 (by decide)).trans ((rc 10 (by decide) (by decide) (by decide)).trans h10)⟩, ?_⟩
      rw [if_pos big]; exact g1
    rw [if_neg (by rw [lt64, an]; exact big), found_app, cp_0] at g1
    have lO' : low 0x200000 = OUT := rfl
    have la : low (UInt64.ofNat a.length) = a.length := by rw [low_of _ (by omega), an]
    have lt : low (c 14) = t := by rw [low_of _ (by omega), h14]
    have oa : slice s1.mem OUT a.length = a := by rw [g3' r3 a.length al]; exact a3 a rfl
    obtain ⟨h5, m2, hm2, g2⟩ := run_more (d := s1.drawn) R.short (.cp 0x200000 (c 14) (UInt64.ofNat a.length)) [] H1 ⟨⟨.inl (by rw [lt]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO', lt, la]; simp only [OUT, size] at *; omega⟩, trivial⟩ g1
    have ef2 : effect O (s1.mem, set (ran c (some a)) 4 15) [.cp 0x200000 (c 14) (UInt64.ofNat a.length)] = (write s1.mem t a, set (ran c (some a)) 4 15) := by rw [effect, effect, Act.on, lO', lt, la, oa]
    have h5 : Holds (write s1.mem t a) (set (ran c (some a)) 4 15) := by have := h5; rw [ef2] at this; exact this
    rw [ef2] at g2; dsimp only at g2
    have W2 : Past t s1.mem (set (ran c (some a)) 4 15) (write s1.mem t a) (set (ran c (some a)) 4 15) := ⟨fun i _ _ _ _ _ i6 => write_off _ _ _ _ (by omega), fun _ _ => rfl⟩
    refine ⟨m2, by omega, ⟨write s1.mem t a, s1.drawn⟩, _, _, r4, h5, Rd1.past K hv ht W2 fun i i1 _ => write_off _ _ _ _ (by simp only [CACHE] at i1; omega), W.trans W2, Sx, ⟨(rc 10 (by decide) (by decide) (by decide)).trans h10, (g_seen _ _ 10 (by decide)).trans ((rc 10 (by decide) (by decide) (by decide)).trans h10)⟩, ?_⟩
    rw [if_neg big]; exact ⟨slice_write .., g2⟩
theorem numbers_len : ∀ (n : Nat) (l : List UInt8), l.length = 4 * n → (numbers l).length = n ∧ ∀ j < n, ∀ y, (numbers l)[j]? = some y → y = (l.getD (4 * j) 0).toUInt64 * 16777216 + (l.getD (4 * j + 1) 0).toUInt64 * 65536 + (l.getD (4 * j + 2) 0).toUInt64 * 256 + (l.getD (4 * j + 3) 0).toUInt64 := by
  intro n; induction n with
  | zero => intro l h; rw [show l = [] from List.eq_nil_of_length_eq_zero (by omega)]; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro l h
    match l, h with
    | a :: b :: c :: d :: t, h =>
      obtain ⟨h1, h2⟩ := ih t (by simp at h; omega)
      refine ⟨by rw [numbers, List.length_cons, h1], fun j hj y hy => ?_⟩
      cases j with
      | zero => rw [numbers] at hy; simp at hy; rw [← hy]; rfl
      | succ j =>
        have := h2 j (by omega) y (by rw [numbers] at hy; simpa using hy)
        rw [this, show 4 * (j + 1) = 4 * j + 4 by omega]; rfl
/-- **a file**: its clusters are read, one after the other -/
theorem filed_ok {O L M st cmd lim v n out s c x ca t l C} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (hthere : low (M.dev v) < O.devs) (ht : Place t) (H : Holds s.mem c) (Rd : Reads L M s.drawn st cmd lim v C s.mem c) (S : SeesStill x c) (h10 : c 10 = ca) (h2 : c 2 = 0) (h14 : (c 14).toNat = t) (h13 : (c 13).toNat ≤ 1048576)
    (h1 : (c 1).toNat = l.length) (ho : slice s.mem OUT l.length = l) (hl : 6 ≤ l.length) (hl2 : l.length ≤ 2097152) (sz z : UInt64) (hz : z = (l.getD 1 0).toUInt64 * 512) (hz0 : z ≠ 0) (hu : (l.getD 1 0).toNat ≤ 128) (hs : sz.toNat ≤ 900000) (hn : UInt64.ofNat l.length = 6 + (sz + z - 1) / z * 4)
    (hr : Comes O n s (Drive.nxt x 16 0x200000 (c 1) (Drive.ce x 46 sz [])) out) :
    Ended O L M st cmd lim v n out t s c ((if bringsAll O (M.dev v) z.toNat (numbers (l.drop 6)) then (.yes ((brought O (M.dev v) z.toNat (numbers (l.drop 6))).take sz.toNat), ca) else (.no, ca + 100000000) : Found × UInt64).1, (if bringsAll O (M.dev v) z.toNat (numbers (l.drop 6)) then (.yes ((brought O (M.dev v) z.toNat (numbers (l.drop 6))).take sz.toNat), ca) else (.no, ca + 100000000) : Found × UInt64).2, C) := by
  have tn := ht.nums
  have pb := (l.getD 1 0).toNat_lt
  have zn : z.toNat = (l.getD 1 0).toNat * 512 := by rw [hz, UInt64.toNat_mul, UInt8.toNat_toUInt64, show UInt64.toNat 512 = 512 from rfl]; omega
  have z0 : z.toNat ≠ 0 := fun h => hz0 (UInt64.toNat_inj.1 h)
  have q1 : (sz + z - 1).toNat = sz.toNat + z.toNat - 1 := by
    have : (sz + z).toNat = sz.toNat + z.toNat := by rw [UInt64.toNat_add]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [this]; simp; omega)), this]; rfl
  obtain ⟨N, hN⟩ : ∃ N, N = (sz.toNat + z.toNat - 1) / z.toNat := ⟨_, rfl⟩
  have N1 : N * z.toNat ≤ sz.toNat + z.toNat - 1 := by rw [hN]; exact Nat.div_mul_le_self _ _
  have N2 : sz.toNat + z.toNat - 1 < N * z.toNat + z.toNat := by have := Nat.lt_div_mul_add (a := sz.toNat + z.toNat - 1) (Nat.pos_of_ne_zero z0); rw [← hN] at this; exact this
  have N3 : N ≤ 2100 := by have : N * 512 ≤ N * z.toNat := Nat.mul_le_mul_left _ (by omega); omega
  have hn : l.length = 6 + 4 * N := by
    have := congrArg UInt64.toNat hn
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, q1, ← hN] at this; simp at this; omega
  obtain ⟨cl, cg⟩ := numbers_len N (l.drop 6) (by rw [List.length_drop]; omega)
  generalize hcs : numbers (l.drop 6) = cs at *
  rw [nxt_app, ce_0] at hr
  have cn : (c 1).toNat ≤ 8406 := by omega
  obtain ⟨m, hm, s1, r1, r3, r4⟩ := run_part (d := s.drawn) R [.ce 46 sz] H ⟨⟨by show UInt64.toNat 46 < 48; decide, trivial⟩, trivial⟩ x 16 0x200000 (c 1) (by show 2097152 + _ ≤ _; simp only [size]; omega) (by omega) (.inr (by decide)) (.inr (.inl (by rw [show UInt64.toNat 0x200000 = 2097152 by decide]; simp only [CELLS]; omega))) hr
  have r4 : s1.drawn = s.drawn := r4
  have ef : effect O (s.mem, c) [.ce 46 sz] = (write s.mem (CELLS + 368) (word sz), set c 46 sz) := rfl
  rw [ef] at r1 r3; dsimp only at r1 r3
  have wl := word_len
  have vw : slice (write s.mem (CELLS + 368) (word sz)) (UInt64.toNat 0x200000) (c 1).toNat = l := by
    rw [h1, show UInt64.toNat 0x200000 = OUT from rfl, slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), ho]
  rw [vw] at r1
  have X : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i := fun i i1 i2 => by rw [r3.at i (by omega) i2, write_off _ _ _ _ (by rw [wl]; omega)]
  obtain ⟨H1, g1⟩ := r1
  generalize hc1 : set (set c 46 sz) 4 16 = c1 at *
  have cc : ∀ j, j ≠ 4 → j ≠ 46 → c1 j = c j := fun j j1 j2 => by rw [← hc1, set_other _ _ _ _ j1, set_other _ _ _ _ j2]
  have c46 : c1 46 = sz := by rw [← hc1, set_other _ _ _ _ (by decide), set_same]
  rw [m_file _ _ (by rw [← hc1, set_same]), nxt_app, file_app, ce_0] at g1
  have rz : rd (seen c1 l) 385 * 512 = z := by rw [rd_view c1 l 385 1 rfl, hz]
  rw [rz] at g1
  have ll : (len (seen c1 l)).toNat = 384 + l.length := by unfold len; rw [show (seen c1 l).length.toUInt64 = UInt64.ofNat (seen c1 l).length from rfl, seen_len]; simp; omega
  rw [List.append_assoc] at g1
  obtain ⟨h5, m2, hm2, g2⟩ := run_more (d := s1.drawn) R.short (.ce 2 0) [] H1 ⟨⟨by show UInt64.toNat 2 < 48; decide, trivial⟩, trivial⟩ g1
  have ef2 : effect O (s1.mem, c1) [.ce 2 0] = (write s1.mem (CELLS + 16) (word 0), set c1 2 0) := rfl
  rw [ef2] at h5 g2; dsimp only at h5 g2
  have n9 : UInt64.toNat 390 = 390 := rfl
  have FR := file_run (O := O) R.short T.long (seen c1 l) (by rw [g_seen _ _ 25 (by decide), show c1 (UInt64.toNat 25) = M.dev v from (cc 25 (by decide) (by decide)).trans Rd.dev]; exact hthere) s1.drawn _ out (c 14) z sz.toNat (len (seen c1 l)) (Nat.pos_of_ne_zero z0) (by omega) hs (by rw [g_seen _ _ 46 (by decide)]; exact congrArg _ c46) ((g_seen _ _ 14 (by decide)).trans (cc 14 (by decide) (by decide)))
    (by rw [h14]; simp only [NEW]; omega) (by rw [h14]; simp only [size]; omega) cs 2100 m2 390 0 (write s1.mem (CELLS + 16) (word 0)) (set c1 2 0) [] (by rw [cl]; exact N3) (by rw [ll, cl, n9]; omega) (by omega)
    (fun j hj q hq => by
      have e := cg j (by omega) cs[j] (List.getElem?_eq_getElem hj)
      have d : ∀ k, (l.drop 6).getD k 0 = l.getD (6 + k) 0 := fun k => by simp [List.getD_eq_getElem?_getD]
      rw [e, d, d, d, d]; rw [n9] at hq
      have qa : ∀ k : UInt64, k.toNat < 4 → (q + k).toNat = 384 + (6 + (4 * j + k.toNat)) := fun k hk => by rw [UInt64.toNat_add]; omega
      unfold Drive.b4; rw [rd_view c1 l q (6 + 4 * j) (by omega), rd_view c1 l _ _ (qa 1 (by decide)), rd_view c1 l _ _ (qa 2 (by decide)), rd_view c1 l _ _ (qa 3 (by decide))]; rfl)
    rfl (fun hne => by
      have : N ≠ 0 := fun z => hne (List.eq_nil_of_length_eq_zero (by rw [cl, z]))
      obtain ⟨N', rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [cl, Nat.mul_comm, Nat.add_sub_cancel]; rw [Nat.add_mul] at N1; simp; omega) (by simp) h5 (by simp [slice]) (by rw [set_same, cl]; simp; omega) g2
  obtain ⟨m3, hm3, w3, c3, h6, g3, Y1, Y2, fin⟩ := FR
  obtain ⟨m4, hm4, s4, g4, K4, d4⟩ := run_nxt R.drive h6 (seen c1 l) 17 0 0 (by decide) (by decide) (.inl rfl) (.inl rfl) g3
  obtain ⟨H4, g4⟩ := g4
  have d4 : s4.drawn = s.drawn := d4.trans r4
  have c3e : ∀ j, j ≠ 2 → j ≠ 4 → j ≠ 46 → set c3 4 17 j = c j := fun j j1 j2 j3 => by rw [set_other _ _ _ _ j2, Y2 j j1, set_other _ _ _ _ j1, cc j j2 j3]
  have c346 : set c3 4 17 46 = sz := by rw [set_other _ _ _ _ (by decide), Y2 46 (by decide), set_other _ _ _ _ (by decide), c46]
  rw [h14] at Y1
  have Z : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < t ∨ t + 1048576 ≤ i → s4.mem i = s.mem i := fun i i1 i2 i3 i4 => by
    rw [K4.at i (by omega) i2]; dsimp only; rw [Y1 i i2 i3 (by omega), write_off _ _ _ _ (by rw [wl]; omega), X i i1 i2]
  have W : Past t s.mem c s4.mem (set c3 4 17) := ⟨fun i i1 i2 i3 _ _ i6 => Z i i1 i2 i3 i6, fun i hi => c3e i (fun z => by subst z; exact absurd hi (by decide)) (fun z => by subst z; exact absurd hi (by decide)) (fun z => by subst z; exact absurd hi (by decide))⟩
  have Rd4 : Reads L M s.drawn st cmd lim v C s4.mem (set c3 4 17) := Rd.past K hv ht W fun i i1 _ => Z i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, SEC] at *; omega)) (.inr (by have := ht.high; omega))
  have Sx := fun vw => seesStill (set c3 4 17) (set c3 4 17) vw (fun _ _ => rfl)
  rw [m_filed _ _ (set_same ..)] at g4
  simp only [g_seen _ _ 2 (by decide), g_seen _ _ 10 (by decide), g_seen _ _ 13 (by decide), g_seen _ _ 46 (by decide), show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 10 = 10 from rfl, show UInt64.toNat 13 = 13 from rfl, show UInt64.toNat 46 = 46 from rfl,
    c3e 10 (by decide) (by decide) (by decide), c3e 13 (by decide) (by decide) (by decide), h10, c346, set_other _ 4 2 _ (show 2 ≠ 4 by decide)] at g4
  rw [g_seen _ _ 25 (by decide), show c1 (UInt64.toNat 25) = M.dev v from (cc 25 (by decide) (by decide)).trans Rd.dev, set_same] at fin
  split at fin
  · rename_i hb; rw [if_pos hb]
    rw [fin.1, if_neg (by decide)] at g4
    have mn : min (UInt64.toNat 0 + z.toNat * cs.length) sz.toNat = sz.toNat := Nat.min_eq_right (by rw [cl, Nat.mul_comm]; simp; omega)
    have f2 := fin.2; rw [mn, List.nil_append, h14] at f2
    generalize (brought O (M.dev v) z.toNat cs).take sz.toNat = a at f2 ⊢
    have al : a.length = sz.toNat := by rw [← f2, slice_len]
    refine ⟨m4, by omega, s4, _, _, d4, H4, Rd4, W, Sx (slice w3 (UInt64.toNat 0) (UInt64.toNat 0)), ⟨(c3e 10 (by decide) (by decide) (by decide)).trans h10, (g_seen _ _ 10 (by decide)).trans ((c3e 10 (by decide) (by decide) (by decide)).trans h10)⟩, ?_⟩
    rw [al]
    by_cases big : (c 13).toNat < sz.toNat
    · rw [if_pos big]; rw [if_pos (by rw [lt64]; exact big)] at g4; exact g4
    · rw [if_neg big]; rw [if_neg (by rw [lt64]; exact big)] at g4
      refine ⟨?_, by rw [show UInt64.ofNat sz.toNat = sz by simp]; exact g4⟩
      rw [slice_congr (w := w3) fun i i1 i2 => K4.at i (by omega) (.inr (by simp only [CELLS]; omega))]; exact f2
  · rename_i hb; rw [if_neg hb]
    rw [if_pos (by simp only [bne_iff_ne]; intro z; rw [z] at fin; simp at fin)] at g4
    exact ⟨m4, by omega, s4, _, _, d4, H4, Rd4, W, Sx (slice w3 (UInt64.toNat 0) (UInt64.toNat 0)), g4⟩
/-- **the answer for the whole path**, a directory or a file -/
theorem ended_ok {O L M st cmd lim v n out s c ca t l C} (hthere : low (M.dev v) < O.devs) (dir : Bool) (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (H : Holds s.mem c) (Rd : Reads L M s.drawn st cmd lim v C s.mem c) (h10 : c 10 = ca) (h2 : c 2 = 0) (h14 : (c 14).toNat = t) (h13 : (c 13).toNat ≤ 1048576)
    (h1 : (c 1).toNat = l.length) (ho : slice s.mem OUT l.length = l) (hl : l.length ≠ 0) (hl2 : l.length ≤ 2097152) (h18 : ¬c 18 < c 19) (h17 : c 17 = if dir then 1 else 0) (hu : dir = false → (l.getD 1 0).toNat ≤ 128) (hr : Comes O n s (answers c (seen c (slice s.mem OUT 8))) out) :
    Ended O L M st cmd lim v n out t s c ((ended O M v dir ca l).1, (ended O M v dir ca l).2, C) := by
  have S := seesStill c c (slice s.mem OUT 8) (fun _ _ => rfl)
  have byte : ∀ i < 8, i < l.length → (slice s.mem OUT 8).getD i 0 = l.getD i 0 := fun i h3 h4 => by rw [slice_get _ _ _ _ h3, ← slice_get s.mem OUT l.length i h4, ho]
  unfold answers at hr; rw [if_neg h18, h17] at hr
  have stop : ∀ {m'}, m' ≤ n → Comes O m' s (Drive.fail (seen c (slice s.mem OUT 8)) (c 10) []) out → Ended O L M st cmd lim v n out t s c (.no, ca, C) := fun hm' h =>
    ⟨_, hm', s, c, _, rfl, H, Rd, (Within.refl _ _).past t, S, by rw [h10] at h; exact h⟩
  cases dir with
  | true =>
    rw [if_pos (show (if true = true then (1 : UInt64) else 0) = 1 from rfl)] at hr; unfold ended; rw [if_pos rfl]
    by_cases b : 1048577 < l.length
    · rw [if_pos (by rw [lt64, h1]; exact b)] at hr; rw [if_pos b]; exact stop (Int.le_refl _) hr
    · rw [if_neg (by rw [lt64, h1]; exact b)] at hr; rw [if_neg b]
      have h := listed_ok K R hv ht H Rd S h10 h14 h13 h1 ho hl b hr; rw [R.lists _ (by rw [List.length_drop]; omega)] at h; exact h
  | false =>
    rw [if_neg (show ¬(if false = true then (1 : UInt64) else 0) = 1 by decide)] at hr; unfold ended; rw [if_neg (by decide)]; dsimp only
    by_cases b : l.length < 6
    · rw [if_pos (by rw [show decide (c 1 < 6) = true from decide_eq_true (by rw [lt64, h1]; exact b)]; rfl)] at hr; rw [if_pos (.inl b)]; exact stop (Int.le_refl _) hr
    rw [show decide (c 1 < 6) = false from decide_eq_false (by rw [lt64, h1]; exact b), Bool.false_or] at hr
    have d : ∀ k, (l.drop 1).getD k 0 = l.getD (1 + k) 0 := fun k => by simp [List.getD_eq_getElem?_getD, Nat.add_comm]
    have e1 : Drive.b4 (seen c (slice s.mem OUT 8)) 386 = num (l.drop 1) := by
      unfold Drive.b4 num; rw [rd_view c _ 386 2 (by decide), rd_view c _ (386 + 1) 3 (by decide), rd_view c _ (386 + 2) 4 (by decide), rd_view c _ (386 + 3) 5 (by decide), byte 2 (by decide) (by omega), byte 3 (by decide) (by omega), byte 4 (by decide) (by omega), byte 5 (by decide) (by omega), d, d, d, d]
    have e2 : rd (seen c (slice s.mem OUT 8)) 385 = (l.getD 1 0).toUInt64 := by rw [rd_view c _ 385 1 (by decide), byte 1 (by decide) (by omega)]
    rw [e1, e2] at hr
    have c1 : c 1 = UInt64.ofNat l.length := UInt64.toNat_inj.1 (by rw [h1]; simp; omega)
    generalize hz : (l.getD 1 0).toUInt64 * 512 = z at *
    by_cases q : z = 0 ∨ UInt64.ofNat l.length ≠ 6 + (num (l.drop 1) + z - 1) / z * 4
    · rw [if_pos (by rw [c1]; simpa using q)] at hr; rw [if_pos (.inr q)]; exact stop (Int.le_refl _) hr
    · rw [if_neg (by rw [c1]; simpa using q)] at hr; rw [if_neg (by rw [not_or]; exact ⟨b, q⟩)]
      by_cases g : 900000 < (num (l.drop 1)).toNat
      · rw [if_pos (by rw [lt64]; exact g)] at hr; rw [if_pos g]
        exact ⟨n, Int.le_refl _, s, c, _, rfl, H, Rd, (Within.refl _ _).past t, S, ⟨h10, (g_seen _ _ 10 (by decide)).trans h10⟩, hr⟩
      rw [if_neg (by rw [lt64]; exact g)] at hr; rw [if_neg g]
      rw [not_or] at q
      exact filed_ok K R T hv hthere ht H Rd S h10 h2 h14 h13 h1 ho (by omega) hl2 _ z hz.symm q.1 (hu rfl) (by omega) (Decidable.not_not.1 q.2) hr
/-! ## Name after name -/
theorem m_once (c : Cells) (v : List UInt8) (h : c 4 = 14) : Drive.m (seen c v) = (if Drive.g (seen c v) 0 == 0 && rd (seen c v) 384 == 1 then Drive.name (seen c v) (Drive.g (seen c v) 18 + 1) [] else Drive.fail (seen c v) (Drive.g (seen c v) 10) []) := by phase h
def NAM : Nat := 0x1311000
/-- the names of the path lie in their place, and `drive` knows how many -/
structure Named (l : List (List UInt8)) (w : Mem) (c : Cells) : Prop where
  many : (c 19).toNat = l.length
  few : l.length < 256
  long : ∀ a ∈ l, a.length = 11
  names : slice w NAM (1 + 11 * l.length) = asking l
theorem flat_eleven (l : List (List UInt8)) (h : ∀ a ∈ l, a.length = 11) : l.flatten.length = 11 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatten_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons]; omega
theorem flat_take (l : List (List UInt8)) (h : ∀ a ∈ l, a.length = 11) : ∀ i ≤ l.length, (l.take i).flatten = l.flatten.take (11 * i) := by
  induction l with
  | nil => intro i hi; simp
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i => rw [List.take_succ_cons, List.flatten_cons, List.flatten_cons, ih (fun b hb => h b (by simp [hb])) i (by simpa using hi), List.take_append, h a (by simp), List.take_of_length_le (l := a) (by rw [h a (by simp)]; omega), show 11 * (i + 1) - 11 = 11 * i by omega]
theorem flat_nth (l : List (List UInt8)) (h : ∀ a ∈ l, a.length = 11) : ∀ i < l.length, (l.flatten.drop (11 * i)).take 11 = l.getD i [] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => rw [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.take_left' (h a (by simp))]; rfl
    | succ i =>
      rw [List.flatten_cons, show 11 * (i + 1) = 11 + 11 * i by omega, ← List.drop_drop, List.drop_left' (h a (by simp)), ih (fun b hb => h b (by simp [hb])) i (by simpa using hi)]; rfl
/-- the question about name `i`, or about the whole path, is written and asked -/
theorem name_ask {O L M st cmd lim v n out s c x ca l C} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (hvv : v < min 254 M.vols.length) (D : Volume) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none)
    (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (H : Holds s.mem c) (Rd : Reads L M s.drawn st cmd lim v C s.mem c) (S : Sees x c) (h2 : c 2 = 0) (h10 : Drive.g x 10 = ca) (N : Named l s.mem c) (i : Nat) (hi : i ≤ l.length) (hr : Comes O n s (Drive.name x (UInt64.ofNat i) []) out) :
    Rounded O L M st cmd lim v n out s (set c 18 (UInt64.ofNat i)) (rounds O M lim v (if i < l.length ∨ c 17 = 1 then 10 else 8) FUEL (asking (l.take i)) 0 0 ca C) := by
  have few := N.few
  have ni : (UInt64.ofNat i).toNat = i := by simp; omega
  have ta : asking (l.take i) = i.toUInt8 :: l.flatten.take (11 * i) := by unfold asking; rw [flat_take l N.long i hi, List.length_take, Nat.min_eq_left hi]
  have fl := flat_eleven l N.long
  have al : (asking (l.take i)).length = 1 + 11 * i := by rw [ta, List.length_cons, List.length_take, fl]; omega
  have g19 : (Drive.g x 19).toNat = l.length := by rw [S 19 (by decide)]; exact N.many
  have c19 : (c 19).toNat = l.length := N.many
  have nam : slice s.mem (NAM + 1) (11 * i) = l.flatten.take (11 * i) := by
    have nn := N.names; rw [slice_append] at nn
    have nn : slice s.mem NAM 1 ++ slice s.mem (NAM + 1) (11 * l.length) = [l.length.toUInt8] ++ l.flatten := nn
    have h := (List.append_inj nn (by rw [slice_len]; rfl)).2
    rw [← slice_take s.mem (NAM + 1) (11 * l.length) _ (by omega), h]
  have fin : ∀ (n' : Int) (w' : Mem) (p : UInt64), n' ≤ n → p = 8 ∨ p = 10 → Holds w' (set c 18 (UInt64.ofNat i)) → slice w' QUE (asking (l.take i)).length = asking (l.take i) → (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → w' i = s.mem i) →
      Comes O n' ⟨w', s.drawn⟩ (Drive.ask x p (UInt64.ofNat (asking (l.take i)).length) 0 0 ca []) out → Rounded O L M st cmd lim v n out s (set c 18 (UInt64.ofNat i)) (rounds O M lim v p FUEL (asking (l.take i)) 0 0 ca C) := by
    intro n' w' p hn' hp H' Q' E' hr'
    have W : Within s.mem (set c 18 (UInt64.ofNat i)) w' (set c 18 (UInt64.ofNat i)) := ⟨fun i i1 i2 _ i4 _ => E' i i1 i2 i4, fun _ _ => rfl⟩
    have R0 : Reads L M s.drawn st cmd lim v C s.mem (set c 18 (UInt64.ofNat i)) := by
      refine ⟨Rd.fixed.stay K hv ⟨fun _ _ => rfl, fun j hj => set_other _ _ _ _ fun z => by subst z; exact absurd hj (by decide)⟩, ?_, Rd.room, Rd.state, ?_, ?_, ?_, ?_, ?_, Rd.rel⟩ <;> rw [set_other _ _ _ _ (by decide)]
      · exact Rd.long
      · exact Rd.nine
      · exact Rd.most
      · exact Rd.vol
      · exact Rd.dev
      · exact Rd.ends
    have R1 : Reads L M s.drawn st cmd lim v C w' (set c 18 (UInt64.ofNat i)) := R0.stay K hv W (Rd.rel.stay fun i i1 _ => E' i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, QUE] at *; omega)))
    have S1 : Sees x (set c 18 (UInt64.ofNat i)) := fun j hj => by rw [set_other _ _ _ _ fun z => by rw [z] at hj; exact absurd hj (by decide)]; exact S j hj
    exact (rounds_ok K R T hv hvv D hD hrf hcmd hp FUEL (s := ⟨w', s.drawn⟩) H' R1 S1 (by rw [set_other _ _ _ _ (by decide)]; exact h2) Q' (by omega) (by rw [fuel_is]; omega) hr').via hn' rfl W
  have m1 : (1 + 11 * UInt64.ofNat i).toNat = 1 + 11 * i := by rw [UInt64.toNat_add, UInt64.toNat_mul, ni]; simp; omega
  have m0 : (11 * UInt64.ofNat i).toNat = 11 * i := by rw [UInt64.toNat_mul, ni]; simp; omega
  have la : UInt64.ofNat (asking (l.take i)).length = 1 + 11 * UInt64.ofNat i := UInt64.toNat_inj.1 (by rw [m1, al]; simp; omega)
  unfold Drive.name at hr
  by_cases h : i < l.length
  · rw [if_pos (.inl h)]
    rw [if_pos (by rw [lt64, g19, ni]; exact h), ask_app, nAM_eq, qUE_eq, ce_0, pk_b, cp_b, h10] at hr
    simp only [List.cons_append, nil_app'] at hr
    have l1 : low 0x1600000 = QUE := rfl
    have l2 : low (0x1600000 + 1) = QUE + 1 := rfl
    have l3 : low (0x1311000 + 1) = NAM + 1 := rfl
    have l4 : low (11 * UInt64.ofNat i) = 11 * i := by rw [low_of _ (by omega), m0]
    obtain ⟨h1, m, hm, hr⟩ := run_more (d := s.drawn) R.short (.ce 18 (UInt64.ofNat i)) [.pk 0x1600000 (UInt64.ofNat i), .cp (0x1311000 + 1) (0x1600000 + 1) (11 * UInt64.ofNat i)] H ⟨⟨by show UInt64.toNat 18 < 48; decide, trivial⟩, ⟨⟨.inl (by rw [l1]; decide), by show low _ + 8 ≤ _; rw [l1]; simp only [QUE, size] at *; omega⟩, ⟨.inl (by rw [l2]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [l3, l2, l4]; simp only [QUE, NAM, size] at *; omega⟩, trivial⟩⟩ hr
    have wl := word_len
    have ef : effect O (s.mem, c) [.ce 18 (UInt64.ofNat i), .pk 0x1600000 (UInt64.ofNat i), .cp (0x1311000 + 1) (0x1600000 + 1) (11 * UInt64.ofNat i)] = (write (write (write s.mem (CELLS + 144) (word (UInt64.ofNat i))) QUE (word (UInt64.ofNat i))) (QUE + 1) (l.flatten.take (11 * i)), set c 18 (UInt64.ofNat i)) := by
      simp only [effect, Act.on, l1, l2, l3, l4, show UInt64.toNat 18 = 18 from rfl, show CELLS + 8 * 18 = CELLS + 144 from rfl]
      rw [slice_other _ _ _ _ _ (.inl (by simp only [NAM, QUE]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), nam]
    rw [ef] at h1 hr; dsimp only at h1 hr
    have tl : (l.flatten.take (11 * i)).length = 11 * i := by rw [List.length_take, fl]; omega
    refine fin m _ 10 (by omega) (by decide) h1 ?_ (fun j j1 j2 j3 => by rw [write_off _ _ _ _ (by rw [tl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]) (by rw [la]; exact hr)
    rw [al, slice_append, ta]
    have e1 : slice (write (write (write s.mem (CELLS + 144) (word (UInt64.ofNat i))) QUE (word (UInt64.ofNat i))) (QUE + 1) (l.flatten.take (11 * i))) QUE 1 = [i.toUInt8] := by
      rw [slice_other _ _ _ _ _ (.inl (by omega))]
      have := slice_part (write s.mem (CELLS + 144) (word (UInt64.ofNat i))) QUE 0 1 (word (UInt64.ofNat i)) (by rw [wl]; decide)
      rw [show slice (write (write s.mem (CELLS + 144) (word (UInt64.ofNat i))) QUE (word (UInt64.ofNat i))) QUE 1 = _ from this]; simp [word, four]
    have e2 := slice_write (write (write s.mem (CELLS + 144) (word (UInt64.ofNat i))) QUE (word (UInt64.ofNat i))) (QUE + 1) (l.flatten.take (11 * i)); rw [tl] at e2
    rw [e1, e2]; rfl
  · have hi : i = l.length := by omega
    have g19' : Drive.g x 19 = UInt64.ofNat i := UInt64.toNat_inj.1 (by rw [g19, ni, hi])
    rw [if_neg (by rw [lt64, g19, ni]; exact h), ask_app, nAM_eq, qUE_eq, ce_0, cp_b, h10, g19', S 17 (by decide)] at hr
    simp only [List.cons_append, nil_app', beq_iff_eq] at hr
    have l1 : low 0x1600000 = QUE := rfl
    have l3 : low 0x1311000 = NAM := rfl
    have l4 : low (1 + 11 * UInt64.ofNat i) = 1 + 11 * i := by rw [low_of _ (by omega), m1]
    have wl := word_len
    have li : l.take i = l := List.take_of_length_le (by omega)
    obtain ⟨h1, m, hm, hr⟩ := run_more (d := s.drawn) R.short (.ce 18 (UInt64.ofNat i)) [.cp 0x1311000 0x1600000 (1 + 11 * UInt64.ofNat i)] H ⟨⟨by show UInt64.toNat 18 < 48; decide, trivial⟩, ⟨⟨.inl (by rw [l1]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [l3, l1, l4]; simp only [QUE, NAM, size] at *; omega⟩, trivial⟩⟩ hr
    have ef : effect O (s.mem, c) [.ce 18 (UInt64.ofNat i), .cp 0x1311000 0x1600000 (1 + 11 * UInt64.ofNat i)] = (write (write s.mem (CELLS + 144) (word (UInt64.ofNat i))) QUE (asking l), set c 18 (UInt64.ofNat i)) := by
      simp only [effect, Act.on, l1, l3, l4, show UInt64.toNat 18 = 18 from rfl, show CELLS + 8 * 18 = CELLS + 144 from rfl]
      rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), hi, N.names]
    rw [ef] at h1 hr; dsimp only at h1 hr
    have al' : (asking l).length = 1 + 11 * i := by rw [← al, li]
    have e17 : (if i < l.length ∨ c 17 = 1 then (10 : UInt64) else 8) = if c 17 = 1 then 10 else 8 := by simp [h]
    rw [e17]
    refine fin m _ _ (by omega) (by split <;> decide) h1 (by rw [li]; exact slice_write ..) (fun j j1 j2 j3 => by rw [write_off _ _ _ _ (by rw [al']; omega), write_off _ _ _ _ (by rw [wl]; omega)]) (by rw [la]; exact hr)
theorem once_two (x : List UInt8) : Once.m x = [1] ∨ Once.m x = [0] := by unfold Once.m; split <;> simp [put]
/-- is the name there exactly once? -/
theorem once_ok {O n s c x out es l i} (R : Ours O) (H : Holds s.mem c) (N : Named l s.mem c) (hi : i < l.length) (h18 : c 18 = UInt64.ofNat i) (h1 : (c 1).toNat = es.length) (ho : slice s.mem OUT es.length = es) (he : es.length ≠ 0) (hb : es.length + 10 ≤ 1048576)
    (hr : Comes O n s (Drive.nxt x 14 0x200000 8 (Drive.run x 13 (c 1 + 10) (Drive.cp x (0x200000 + 1) 11 (c 1 - 1) (Drive.cp x (0x1311000 + 1 + 11 * c 18) 0 11 [])))) out) :
    ∃ m < n, ∃ s1 c1, ∃ y, s1.drawn = s.drawn ∧ Holds s1.mem c1 ∧ (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → s1.mem i = s.mem i) ∧ (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → c1 j = c j) ∧ (∀ j ∈ calm, c1 j = c j) ∧ Sees y c1 ∧ (∀ i : UInt64, i.toNat < 48 → Drive.g y i = c1 i.toNat) ∧
      if Once.m (l.getD i [] ++ es.drop 1) = [1] then Comes O m s1 (Drive.name y (UInt64.ofNat (i + 1)) []) out else Comes O m s1 (Drive.fail y (c 10) []) out := by
  have few := N.few
  have ni : (UInt64.ofNat i).toNat = i := by simp; omega
  have len : (l.getD i []).length = 11 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact N.long _ (List.getElem_mem _)
  have fl := flat_eleven l N.long
  rw [nxt_app, h18, cp_0, cp_b, run_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  have l0 : low 0 = 0 := rfl
  have l11 : low 11 = 11 := rfl
  have l13 : low 13 = 13 := rfl
  have lO : low (0x200000 + 1) = OUT + 1 := rfl
  have p1 : (0x1311000 + 1 + 11 * UInt64.ofNat i).toNat = NAM + 1 + 11 * i := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, ni, show (0x1311000 + 1 : UInt64).toNat = 19992577 by decide, show UInt64.toNat 11 = 11 from rfl]; simp only [NAM]; omega
  have lN : low (0x1311000 + 1 + 11 * UInt64.ofNat i) = NAM + 1 + 11 * i := by rw [low_of _ (by rw [p1]; simp only [NAM]; omega), p1]
  have dl : (es.drop 1).length = es.length - 1 := List.length_drop
  have n1 : (c 1 - 1).toNat = es.length - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h1]; simp; omega)), h1]; rfl
  have l1 : low (c 1 - 1) = es.length - 1 := by rw [low_of _ (by omega), n1]
  have n2 : (c 1 + 10).toNat = es.length + 10 := by rw [UInt64.toNat_add, h1]; simp; omega
  have l2 : low (c 1 + 10) = 11 + (es.length - 1) := by rw [low_of _ (by omega), n2]; omega
  have e1 : slice s.mem (NAM + 1 + 11 * i) 11 = l.getD i [] := by
    have nn := N.names; rw [slice_append] at nn
    have nn : slice s.mem NAM 1 ++ slice s.mem (NAM + 1) (11 * l.length) = [l.length.toUInt8] ++ l.flatten := nn
    have h := (List.append_inj nn (by rw [slice_len]; rfl)).2
    rw [← flat_nth l N.long i hi, ← h, slice_drop _ _ _ _ (by omega), slice_take _ _ _ _ (by omega)]
  have e2 : slice (write s.mem 0 (l.getD i [])) (OUT + 1) (es.length - 1) = es.drop 1 := by
    rw [slice_other _ _ _ _ _ (.inr (by rw [len]; decide)), ← slice_drop _ _ _ _ (by omega), ho]
  have e3 : slice (write (write s.mem 0 (l.getD i [])) 11 (es.drop 1)) 0 (11 + (es.length - 1)) = l.getD i [] ++ es.drop 1 := by
    have a1 := slice_write s.mem 0 (l.getD i []); rw [len] at a1
    have a2 := slice_write (write s.mem 0 (l.getD i [])) 11 (es.drop 1); rw [dl] at a2
    rw [slice_append, Nat.zero_add, a2, slice_other _ _ _ _ _ (.inl (by omega)), a1]
  have ef : effect O (s.mem, c) [.cp (0x1311000 + 1 + 11 * UInt64.ofNat i) 0 11, .cp (0x200000 + 1) 11 (c 1 - 1), .prog 13 (c 1 + 10)] =
      (after (write (write s.mem 0 (l.getD i [])) 11 (es.drop 1)) (O.program 13 (l.getD i [] ++ es.drop 1)), ran c (O.program 13 (l.getD i [] ++ es.drop 1))) := by
    simp only [effect, Act.on, l0, l11, l13, lO, lN, l1, l2, e1, e2, e3]
  obtain ⟨m, hm, s1, r1, r3, r4⟩ := run_part (d := s.drawn) R [.cp (0x1311000 + 1 + 11 * UInt64.ofNat i) 0 11, .cp (0x200000 + 1) 11 (c 1 - 1), .prog 13 (c 1 + 10)] H ⟨⟨.inr (by rw [l0, l11]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lN, l0, l11]; simp only [NAM, size] at *; omega⟩, ⟨.inr (by rw [l11, l1]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lO, l11, l1]; simp only [OUT, size] at *; omega⟩, ⟨by show low 13 ≠ 15 ∧ low 13 < MANY; rw [l13]; decide, by show low _ ≤ _; rw [l2]; omega⟩, trivial⟩ x 14 0x200000 8 (by decide) (by decide) (.inr (by decide)) (.inr (.inl (by decide))) hr
  have r4 : s1.drawn = s.drawn := r4
  rw [ef] at r1 r3; dsimp only at r1 r3
  have sh := R.short 13 (l.getD i [] ++ es.drop 1)
  have pr := R.once (l.getD i [] ++ es.drop 1)
  have never := R.once' (l.getD i [] ++ es.drop 1) (by rw [List.length_append, len, List.length_drop]; omega)
  have tw := once_two (l.getD i [] ++ es.drop 1)
  obtain ⟨-, a2, a3⟩ := after_holds ((H.other 0 (l.getD i []) (.inr (by rw [len]; decide))).other 11 (es.drop 1) (.inr (by rw [dl]; simp only [CELLS]; omega))) (O.program 13 (l.getD i [] ++ es.drop 1)) sh
  generalize O.program 13 (l.getD i [] ++ es.drop 1) = res at *
  have rc : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 4 → set (ran c res) 4 14 j = c j := fun j j0 j1 j4 => by
    rw [set_other _ _ _ _ j4]; cases res <;> (rw [ran, set_other _ _ _ _ j1, set_other _ _ _ _ j0])
  generalize hvw : slice (after (write (write s.mem 0 (l.getD i [])) 11 (es.drop 1)) res) (UInt64.toNat 0x200000) (UInt64.toNat 8) = vw at r1
  obtain ⟨H1, g1⟩ := r1
  rw [m_once _ _ (set_same ..)] at g1
  rw [g_seen _ _ 0 (by decide), g_seen _ _ 18 (by decide), g_seen _ _ 10 (by decide), show UInt64.toNat 18 = 18 from rfl, show UInt64.toNat 10 = 10 from rfl, show UInt64.toNat 0 = 0 from rfl, rc 18 (by decide) (by decide) (by decide), rc 10 (by decide) (by decide) (by decide), h18, show UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) by simp, rd_view _ vw 384 0 rfl, set_other _ _ _ _ (by decide)] at g1
  refine ⟨m, hm, s1, _, _, r4, H1, fun i i1 i2 => by rw [r3.at i (by omega) i2, a2.at i i1 i2, write_off _ _ _ _ (by rw [dl]; omega), write_off _ _ _ _ (by rw [len]; omega)], rc, fun j hj => rc j (fun z => by subst z; exact absurd hj (by decide)) (fun z => by subst z; exact absurd hj (by decide)) (fun z => by subst z; exact absurd hj (by decide)), sees _ _ vw fun _ _ => rfl, fun j hj => g_seen _ _ j hj, ?_⟩
  cases res with
  | none => exact absurd rfl never
  | some a =>
    have b0 : 0 < a.length → vw.getD 0 0 = a.getD 0 0 := fun h => by
      have := sh a rfl
      rw [← hvw, show UInt64.toNat 0x200000 = OUT from rfl, show UInt64.toNat 8 = 8 from rfl, slice_get _ _ _ _ (by decide), ← slice_get (after (write (write s.mem 0 (l.getD i [])) 11 (es.drop 1)) (some a)) OUT a.length 0 h, a3 a rfl]
    rw [ran, set_other _ _ _ _ (by decide), set_same] at g1
    have := pr a rfl
    rcases tw with q | q <;> rw [q] at this <;> subst this
    · rw [if_pos q]; rw [b0 (by decide), if_pos (by decide)] at g1; exact g1
    · rw [if_neg (by rw [q]; decide)]; rw [b0 (by decide), if_neg (by decide)] at g1; exact g1
/-- the rest of the search, from name `i` on -/
def searching (O : Outside) (M : Machine) (lim : UInt64) (v : Nat) (dir : Bool) (l : List (List UInt8)) (j i : Nat) (c : UInt64) (C : Cache) : Found × UInt64 × Cache :=
  match checks O M lim v l j i c C with
  | (false, c, C) => (.no, c, C)
  | (true, c, C) => match rounds O M lim v (if dir then 10 else 8) FUEL (asking l) 0 0 c C with
    | (none, c, C) => (.no, c, C)
    | (some a, c, C) => ((ended O M v dir c a).1, (ended O M v dir c a).2, C)
theorem searching_none {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {dir : Bool} {l : List (List UInt8)} {j i : Nat} {c c' : UInt64} {C C' : Cache} (h : rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 c C = (none, c', C')) : searching O M lim v dir l (j + 1) i c C = (.no, c', C') := by unfold searching; unfold checks; rw [h]
theorem searching_big {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {dir : Bool} {l : List (List UInt8)} {j i : Nat} {c c' : UInt64} {C C' : Cache} {es} (h : rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 c C = (some es, c', C')) (b : 1048576 < es.length + 10) : searching O M lim v dir l (j + 1) i c C = (.no, c', C') := by unfold searching; unfold checks; rw [h]; dsimp only; rw [if_pos b]
theorem searching_next {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {dir : Bool} {l : List (List UInt8)} {j i : Nat} {c c' : UInt64} {C C' : Cache} {es} (h : rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 c C = (some es, c', C')) (b : ¬1048576 < es.length + 10) (q : Once.m (l.getD i [] ++ es.drop 1) = [1]) : searching O M lim v dir l (j + 1) i c C = searching O M lim v dir l j (i + 1) c' C' := by
  have e : checks O M lim v l (j + 1) i c C = checks O M lim v l j (i + 1) c' C' := by
    conv => lhs; unfold checks
    rw [h]; dsimp only; rw [if_neg b, if_pos q]
  unfold searching; rw [e]
theorem searching_bad {O : Outside} {M : Machine} {lim : UInt64} {v : Nat} {dir : Bool} {l : List (List UInt8)} {j i : Nat} {c c' : UInt64} {C C' : Cache} {es} (h : rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 c C = (some es, c', C')) (b : ¬1048576 < es.length + 10) (q : ¬Once.m (l.getD i [] ++ es.drop 1) = [1]) : searching O M lim v dir l (j + 1) i c C = (.no, c', C') := by unfold searching; unfold checks; rw [h]; dsimp only; rw [if_neg b, if_neg q]
theorem Named.stay {l w c w' c'} (N : Named l w c) (h : ∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → i < QUE ∨ QUE + 2097152 ≤ i → i < CACHE → w' i = w i) (h19 : c' 19 = c 19) : Named l w' c' := by
  have f := N.few
  refine ⟨by rw [h19]; exact N.many, f, N.long, ?_⟩
  rw [slice_congr (w := w) fun i i1 i2 => h i (by simp only [NAM] at i1; omega) (by simp only [NAM, CELLS] at *; omega) (by simp only [NAM, SEC] at *; omega) (by simp only [NAM, QUE] at *; omega) (by simp only [NAM, CACHE] at *; omega)]; exact N.names
/-- **all names, and then what is at the path** -/
theorem names_ok {O L M st cmd lim v out t l} (dir : Bool) (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 4000) (ht : Place t) (hvv : v < min 254 M.vols.length) (D : Volume) (hD : M.vols[v]? = some D) (hrf : Volumes.refused D = none)
    (hcmd : 0 < cmd.toNat ∧ cmd.toNat < 2 ^ 55) (j : Nat) : ∀ {n s c x ca C} (i : Nat), i + j = l.length → Holds s.mem c → Reads L M s.drawn st cmd lim v C s.mem c → Sees x c → c 2 = 0 → Drive.g x 10 = ca → Named l s.mem c → (c 14).toNat = t → (c 13).toNat ≤ 1048576 → (c 17 = if dir then 1 else 0) →
      Comes O n s (Drive.name x (UInt64.ofNat i) []) out → Ended O L M st cmd lim v n out t s c (searching O M lim v dir l j i ca C) := by
  induction j with
  | zero =>
    intro n s c x ca C i hi H Rd S h2 h10 N h14 h13 h17 hr
    have N0 := name_ask K R T hv hvv D hD hrf hcmd H Rd S h2 h10 N i (by omega) hr
    have pe : (if i < l.length ∨ c 17 = 1 then (10 : UInt64) else 8) = if dir then 10 else 8 := by
      have : ¬i < l.length := by omega
      rw [h17]; cases dir <;> simp [this]
    rw [pe, List.take_of_length_le (by omega)] at N0
    unfold searching checks; dsimp only
    generalize he : rounds O M lim v (if dir then 10 else 8) FUEL (asking l) 0 0 ca C = r at *
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨m, hm, s2, c2, d2, H2, Rd2, W2, h5⟩ := N0
    have W0 : Past t s.mem c s.mem (set c 18 (UInt64.ofNat i)) := ⟨fun _ _ _ _ _ _ _ => rfl, fun j hj => set_other _ _ _ _ fun z => by subst z; exact absurd hj (by decide)⟩
    have W := W0.trans (W2.past t)
    cases r1 with
    | none =>
      obtain ⟨y, Sy, h5⟩ := h5
      exact ⟨m, hm, s2, c2, y, d2, H2, Rd2, W, Sy.still, h5⟩
    | some a =>
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h5
      have few := N.few
      have c18 : c2 18 = UInt64.ofNat i := (W2.2 18 (by decide)).trans (set_same ..)
      have ni : (UInt64.ofNat i).toNat = i := by simp; omega
      have an := got_two g1 g2 g4 g6 g8 g10 g9
      exact (ended_ok (T.there v hvv D hD hrf) dir K R T hv ht H2 (by rw [d2]; exact Rd2) g3 g5 (by rw [W.2 14 (by decide)]; exact h14) (by rw [W.2 13 (by decide)]; exact h13) g6 g8 g10 g7 (by rw [lt64, c18, W.2 19 (by decide), ni, N.many]; omega) (by rw [W.2 17 (by decide)]; exact h17) (fun q => by
        subst q; obtain ⟨q, g, two⟩ := rounds_got _ he; subst g; exact Fat.Long.m_unit _ two) an).via hm d2 W
  | succ j ih =>
    intro n s c x ca C i hi H Rd S h2 h10 N h14 h13 h17 hr
    have N0 := name_ask K R T hv hvv D hD hrf hcmd H Rd S h2 h10 N i (by omega) hr
    rw [if_pos (.inl (by omega))] at N0
    generalize hrr : rounds O M lim v 10 FUEL (asking (l.take i)) 0 0 ca C = r at *
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨m, hm, s2, c2, d2, H2, Rd2, W2, h5⟩ := N0
    have W0 : Past t s.mem c s.mem (set c 18 (UInt64.ofNat i)) := ⟨fun _ _ _ _ _ _ _ => rfl, fun j hj => set_other _ _ _ _ fun z => by subst z; exact absurd hj (by decide)⟩
    have W := W0.trans (W2.past t)
    cases r1 with
    | none =>
      obtain ⟨y, Sy, h5⟩ := h5
      rw [searching_none hrr]; exact ⟨m, hm, s2, c2, y, d2, H2, Rd2, W, Sy.still, h5⟩
    | some es =>
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h5
      have an := got_two g1 g2 g4 g6 g8 g10 g9
      have few := N.few
      have c18 : c2 18 = UInt64.ofNat i := (W2.2 18 (by decide)).trans (set_same ..)
      have c19 : c2 19 = c 19 := W.2 19 (by decide)
      have ni : (UInt64.ofNat i).toNat = i := by simp; omega
      unfold answers at an; rw [if_pos (by rw [lt64, c18, c19, ni, N.many]; omega)] at an
      by_cases b : 1048576 < es.length + 10
      · have n2 : (c2 1 + 10).toNat = es.length + 10 := by rw [UInt64.toNat_add, g6]; simp; omega
        rw [if_pos (by rw [lt64, n2]; exact b), g3] at an
        rw [searching_big hrr b]; exact ⟨m, hm, s2, c2, _, d2, H2, Rd2, W, seesStill _ _ _ fun _ _ => rfl, an⟩
      · have n2 : (c2 1 + 10).toNat = es.length + 10 := by rw [UInt64.toNat_add, g6]; simp; omega
        rw [if_neg (by rw [lt64, n2]; exact b)] at an
        have N2 : Named l s2.mem c2 := N.stay (fun i i1 i2 i3 i4 i5 => W2.1 i i1 i2 i3 i4 i5) c19
        obtain ⟨m3, hm3, s3, c3, y, d3, H3, E3, F3, G3, Sy, Gy, h6⟩ := once_ok R H2 N2 (by omega) c18 g6 g8 g10 (by omega) an
        have W3 : Past t s2.mem c2 s3.mem c3 := ⟨fun i i1 i2 _ _ _ _ => E3 i i1 i2, fun i hi => G3 i (still_calm i hi)⟩
        have Rd3 := Rd2.past K hv ht W3 fun i i1 _ => E3 i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega))
        have dd : s3.drawn = s.drawn := d3.trans d2
        split at h6
        · rename_i hq; rw [searching_next hrr b hq]
          exact (ih (i + 1) (by omega) H3 (by rw [dd]; exact Rd3) Sy ((F3 2 (by decide) (by decide) (by decide)).trans g5) ((Gy 10 (by decide)).trans ((F3 10 (by decide) (by decide) (by decide)).trans g3)) (N2.stay (fun i i1 i2 _ _ _ => E3 i i1 i2) (F3 19 (by decide) (by decide) (by decide)))
            (by rw [(W.trans W3).2 14 (by decide)]; exact h14) (by rw [(W.trans W3).2 13 (by decide)]; exact h13) (by rw [(W.trans W3).2 17 (by decide)]; exact h17) h6).via (n := n) (by omega) dd (W.trans W3)
        · rename_i hq; rw [searching_bad hrr b hq]
          rw [g3] at h6
          exact ⟨m3, by omega, s3, c3, y, dd, H3, Rd3, W.trans W3, Sy.still, h6⟩
end Base
