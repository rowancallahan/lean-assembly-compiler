-- SPDX-License-Identifier: GPL-2.0-only
import Walking
/-! # `drive` answers `step`'s wish for a file or a directory with what the specification's disk has -/
namespace Base
open Volumes (Volume)
open Step (kind payload state big4 call reply program fileEvent)
open Tree (enc Path)
/-- a path that is for `find` -/
def wide (path : Text) : Prop := 2 ≤ path.length ∧ path.drop (path.length - 2) = txt "//"
instance (path : Text) : Decidable (wide path) := inferInstanceAs (Decidable (_ ∧ _))
instance (O : Outside) (M : Machine) (path : Text) : Decidable (Lists O M path) := inferInstanceAs (Decidable ((_ ∧ _) ∧ _))
/-- how much work a command may be, and how much more `find` may be -/
def LIM : UInt64 := 1000000000
def fresh : Cache := fun _ => none
def first (O : Outside) (M : Machine) (path : Text) : Found × UInt64 × Cache := lookAt O M LIM path 0 fresh
/-- **at these paths `drive` finds nothing**: a sector cannot be read, or a program gives up, or it is too much work. What this is, is said by the functions `lookAt` and `finding`, from the disks and the programs alone -/
def lost (O : Outside) (M : Machine) (path : Text) : Bool :=
  if wide path then ¬Lists O M path.dropLast ∧ ((first O M path.dropLast).1.none' ∨ finding O M ((first O M path.dropLast).2.1 + 500000000) 1000 500000 [path.dropLast] (first O M path.dropLast).2.1 (first O M path.dropLast).2.2 = none)
  else ¬Lists O M path ∧ (first O M path).1.none'
/-- the directories that `find` leaves out, counted from the last -/
def slow (O : Outside) (M : Machine) (path : Text) : Nat → Bool :=
  slows O M ((first O M path.dropLast).2.1 + 500000000) 1000 500000 [path.dropLast] (first O M path.dropLast).2.1 (first O M path.dropLast).2.2
/-- the disk of the specification, as this machine finds it -/
def theDisk (O : Outside) (M : Machine) : Disk := Volumes.disk M.vols (lost O M) (slow O M)
/-- between two commands: all marks of kept sectors are old -/
def Stale (cmd : UInt64) (w : Mem) : Prop := ∀ j < 4096, ∃ a b, Mark w j a b ∧ a.toNat < cmd.toNat * 256 + 256
theorem Rel.stale {M cmd C w} (h : Rel M cmd C w) : Stale cmd w := fun j hj => by obtain ⟨a, b, m, h1, _⟩ := h j hj; exact ⟨a, b, m, h1⟩
theorem Stale.rel {cmd w} (M : Machine) (h : Stale cmd w) (hc : cmd.toNat < 2 ^ 55) : Rel M (cmd + 1) fresh w := fun j hj => by
  obtain ⟨a, b, m, h1⟩ := h j hj
  have : (cmd + 1).toNat = cmd.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  exact ⟨a, b, m, by omega, by show a.toNat < _; omega⟩
/-- what is so whenever `step` has answered -/
def Rest (L : Look) (M : Machine) (d : List (Nat × Nat × List UInt8)) (cmd : UInt64) (w : Mem) (c : Cells) : Prop := Kept' L d w c ∧ (Fixed L M d w c ∧ c 9 = cmd ∧ Stale cmd w)
theorem During.rest {L M d st cmd lim C w c} (h : During L M d st cmd lim C w c) : Holding (Rest L M d cmd) st w c := ⟨h.long, h.room, h.state, h.fixed.pic, h.fixed, h.nine, h.rel.stale⟩
theorem Stale.stay {cmd w w'} (h : Stale cmd w) (e : ∀ j < 4096, ∀ k ≤ 8, slice w' (CACHE + 1024 * j + k) 8 = slice w (CACHE + 1024 * j + k) 8) : Stale cmd w' := fun j hj => by
  obtain ⟨a, b, ⟨m1, m2⟩, h1⟩ := h j hj
  exact ⟨a, b, ⟨(e j hj 0 (by decide)).trans m1, (e j hj 8 (by decide)).trans m2⟩, h1⟩
/-- what `Fixed` needs: these places and cells are as they were -/
theorem Fixed.same {L M d w c w' c'} (K : L.Ok) (hv : (heads M.vols).length ≤ 1000) (F : Fixed L M d w c) (h : ∀ i, HED ≤ i ∧ i < SEC ∨ FONT ≤ i ∧ i < NEW → w' i = w i) (hc : ∀ i ∈ [5, 6, 31, 33, 34, 36, 37], c' i = c i) : Fixed L M d w' c' := by
  have g := K.grid; have P := F.pic
  have so : slice w' OLD (L.r.toNat * L.row) = slice w OLD (L.r.toNat * L.row) := slice_congr fun i i1 i2 => h i (.inr (by simp only [FONT, OLD, NEW] at *; omega))
  refine ⟨⟨P.looks.stay K.small (hc 5 (by decide)) (hc 6 (by decide)) (hc 33 (by decide)) (hc 34 (by decide)) (hc 36 (by decide)) fun i i1 i2 => h i (.inr (by simp only [FONT, OLD, NEW] at *; omega)), ?_, P.around⟩, by rw [hc 31 (by decide)]; exact F.long, ?_, fun k hk => ?_⟩
  · rw [so, hc 37 (by decide)]; exact P.below
  · rw [slice_congr (w := w) fun i i1 i2 => h i (.inl (by simp only [HED, SEC] at *; omega))]; exact F.head
  · rw [slice_congr (w := w) fun i i1 i2 => h i (.inl (by simp only [HED, MAP, SEC] at *; omega))]; exact F.map k hk
theorem rest_calm {L M d cmd} (K : L.Ok) (hv : (heads M.vols).length ≤ 1000) : Calm (Rest L M d cmd) := by
  intro w w' c c' ⟨_, F, h9, S⟩ hc hw
  have at1 : ∀ i, HED ≤ i ∧ i < SEC ∨ FONT ≤ i ∧ i < NEW → w' i = w i := fun i hi => by
    have := hw i 1 (by simp only [HED, SEC, FONT, NEW] at *; omega) (.inr (by simp only [HED, SEC, FONT, NEW, CELLS] at *; omega)) (.inl (by simp only [HED, SEC, FONT, NEW, ST] at *; omega))
    simpa [slice] using this
  have F' := F.same K hv at1 fun i hi => hc i (by revert i; decide) (by revert i; decide)
  exact ⟨F'.pic, F', by rw [hc 9 (by decide) (by decide)]; exact h9, S.stay fun j _ k _ => hw _ 8 (by simp only [CACHE]; omega) (.inr (by simp only [CACHE, CELLS]; omega)) (.inr (by simp only [CACHE, EV]; omega))⟩
/-- the wish is taken apart: how much there may be, and the path -/
theorem wish (o : List UInt8) (N : Nat) (hN : N = (payload o).length) (h3 : 3 < N) (v : List UInt8) (hv : ∀ i < 300, i < 5 + N → v.getD i 0 = o.getD i 0) (hl : 5 + N ≤ o.length) :
    big4 (v.drop 5) = big4 (payload o) ∧ ∀ i, 4 ≤ i → i < N → i < 290 → v.getD (5 + i) 0 = ((payload o).drop 4).getD (i - 4) 0 := by
  have p : ∀ i < N, (payload o).getD i 0 = o.getD (5 + i) 0 := fun i hi => by
    rw [payload, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by rw [hN, payload, List.length_take] at hi; omega), List.getElem?_drop]
  have dd : ∀ (l : List UInt8) (a i : Nat), (l.drop a).getD i 0 = l.getD (a + i) 0 := fun l a i => by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  refine ⟨?_, fun i i1 i2 i3 => ?_⟩
  · unfold big4; rw [dd, dd, dd, dd, p 0 (by omega), p 1 (by omega), p 2 (by omega), p 3 (by omega), hv _ (by omega) (by omega), hv _ (by omega) (by omega), hv _ (by omega) (by omega), hv _ (by omega) (by omega)]
  · rw [dd, show 4 + (i - 4) = i by omega, p i i2, hv _ (by omega) (by omega)]
/-- the records of `open'`: a new command begins, and the path is put to its place -/
theorem opened {O L M d cmd c o s1 c1 N out n} (K : L.Ok) (R : Ours O) (hv : (heads M.vols).length ≤ 1000) (hcmd : cmd.toNat < 2 ^ 55) (T : Taken (Rest L M d cmd) c o s1 c1 N) (hN : 3 < N) (path : Text) (hp : path = (payload o).drop 4) (pl : path.length < 255) (l B : UInt64) (hl : l.toNat = path.length) (r : List UInt8)
    (hr : obeys O n s1 (bytes [.ce 11 LIM, .ce 10 0, .ce 9 (cmd + 1), .ce 32 B, .cp (0x200000 + 9) 0x1310000 l] ++ r) = some out) :
    ∃ m < n, ∃ s2 c2, s2.drawn = s1.drawn ∧ Holds s2.mem c2 ∧ During L M d (state o) (cmd + 1) LIM fresh s2.mem c2 ∧ c2 10 = 0 ∧ c2 32 = B ∧ slice s2.mem PTH path.length = path ∧ obeys O m s2 r = some out := by
  have hn := T.long
  have pn : path.length + 4 = N := by rw [hp, List.length_drop]; omega
  have ps : slice s1.mem (OUT + 9) path.length = path := by
    have := T.payload 4 path.length (by omega); rw [← hp, List.take_length] at this; exact this
  have lO : low (0x200000 + 9) = OUT + 9 := rfl
  have lP : low 0x1310000 = PTH := rfl
  have a1 : low l = path.length := by rw [low_of _ (by omega), hl]
  have wl := word_len
  obtain ⟨H2, m, hm, g⟩ := run_more (d := s1.drawn) R.short (.ce 11 LIM) [.ce 10 0, .ce 9 (cmd + 1), .ce 32 B, .cp (0x200000 + 9) 0x1310000 l] T.holds ⟨by show UInt64.toNat 11 < 48; decide, fun _ => ⟨by show UInt64.toNat 10 < 48; decide, fun _ => ⟨by show UInt64.toNat 9 < 48; decide, fun _ => ⟨by show UInt64.toNat 32 < 48; decide, fun _ => ⟨.inl (by rw [lP]; decide), fun _ => trivial⟩⟩⟩⟩⟩ hr
  have ef : effect O (s1.mem, c1) [.ce 11 LIM, .ce 10 0, .ce 9 (cmd + 1), .ce 32 B, .cp (0x200000 + 9) 0x1310000 l] =
      (write (write (write (write (write s1.mem (CELLS + 88) (word LIM)) (CELLS + 80) (word 0)) (CELLS + 72) (word (cmd + 1))) (CELLS + 256) (word B)) PTH path, set (set (set (set c1 11 LIM) 10 0) 9 (cmd + 1)) 32 B) := by
    show effect O (write (write (write (write s1.mem (CELLS + 88) (word LIM)) (CELLS + 80) (word 0)) (CELLS + 72) (word (cmd + 1))) (CELLS + 256) (word B), set (set (set (set c1 11 LIM) 10 0) 9 (cmd + 1)) 32 B) [.cp (0x200000 + 9) 0x1310000 l] = _
    simp only [effect, Act.on, lO, lP, a1]
    rw [slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS]; omega)), ps]
  rw [ef] at H2 g; dsimp only at H2 g
  generalize hw : write (write (write (write (write s1.mem (CELLS + 88) (word LIM)) (CELLS + 80) (word 0)) (CELLS + 72) (word (cmd + 1))) (CELLS + 256) (word B)) PTH path = w2 at H2 g
  have X : ∀ i, HED ≤ i → w2 i = s1.mem i := fun i i1 => by
    simp only [HED] at i1
    rw [← hw, write_off _ _ _ _ (by simp only [PTH]; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS]; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS]; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS]; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS]; omega)]
  have J := T.holding; obtain ⟨-, F, h9, S⟩ := J.rest
  have J3 := J.room
  refine ⟨m, hm, ⟨w2, s1.drawn⟩, _, rfl, H2, ⟨F.same K hv (fun i hi => X i (by simp only [HED, FONT] at *; omega)) fun i hi => ?_, ?_, J3, ?_, ?_, ?_, ?_⟩, ?_, set_same .., ?_, g⟩
  · rw [set_other _ _ _ _ fun z => by rw [z] at hi; exact absurd hi (by decide), set_other _ _ _ _ fun z => by rw [z] at hi; exact absurd hi (by decide), set_other _ _ _ _ fun z => by rw [z] at hi; exact absurd hi (by decide), set_other _ _ _ _ fun z => by rw [z] at hi; exact absurd hi (by decide)]
  · rw [← J.long]; simp [set]
  · rw [slice_congr (w := s1.mem) fun i i1 _ => X i (by simp only [HED, ST] at *; omega)]; exact J.state
  · simp [set]
  · simp [set]
  · exact (S.stay fun j _ k _ => slice_congr fun i i1 _ => X i (by simp only [HED, CACHE] at *; omega)).rel M hcmd
  · simp [set]
  · rw [← hw]; exact slice_write ..
/-- `find` begins: the directory of the path is the only one to be looked into -/
theorem begin_ok {O L M st cmd n s c x C out} {p : Text} (K : L.Ok) (R : Ours O) (hv : (heads M.vols).length ≤ 1000) (H : Holds s.mem c) (D : During L M s.drawn st cmd LIM C s.mem c) (S : Sees x c) (hp : p.length < 255) (h12 : c 12 = UInt64.ofNat p.length) (hpt : slice s.mem PTH p.length = p) (ca : UInt64) (h10 : c 10 = ca)
    (g10 : Drive.g x 10 = ca) (hr : obeys O n s (Drive.begin' x []) = some out) :
    ∃ m < n, ∃ s2 c2, s2.drawn = s.drawn ∧ Goes O m out s2 c2 (slice s2.mem TOD 256) ∧ During L M s.drawn st cmd (ca + 500000000) C s2.mem c2 ∧ Walking 999 500000 [p] [] ca s2.mem c2 (slice s2.mem TOD 256) ∧ c2 32 = c 32 := by
  have ne : enc [p] = p ++ [10] := by simp [enc]
  have g12 : Drive.g x 12 = UInt64.ofNat p.length := (S 12 (by decide)).trans h12
  unfold Drive.begin' Drive.dirs at hr
  rw [nxt_app, tOD_eq, pTH_eq, cp_0, pk_b, ce_b, ce_b, ce_b, ce_b, ce_b, g12, g10] at hr
  simp only [List.cons_append, nil_app'] at hr
  have np : (UInt64.ofNat p.length).toNat = p.length := by simp; omega
  have lD : low 0x1A00000 = TOD := rfl
  have lP : low 0x1310000 = PTH := rfl
  have a1 : low (UInt64.ofNat p.length) = p.length := by rw [low_of _ (by omega), np]
  have s1 : (0x1A00000 + UInt64.ofNat p.length).toNat = TOD + p.length := by rw [UInt64.toNat_add, np, show UInt64.toNat 0x1A00000 = 27262976 by decide]; simp only [TOD]; omega
  have a2 : low (0x1A00000 + UInt64.ofNat p.length) = TOD + p.length := by rw [low_of _ (by rw [s1]; simp only [TOD]; omega), s1]
  have wl := word_len
  generalize hw : write (write (write (write (write (write (write s.mem TOD p) (TOD + p.length) (word 10)) (CELLS + 224) (word 0)) (CELLS + 216) (word 500000)) (CELLS + 208) (word 999)) (CELLS + 88) (word (ca + 500000000))) (CELLS + 232) (word (UInt64.ofNat p.length + 1)) = w2
  generalize hc : set (set (set (set (set c 28 0) 27 500000) 26 999) 11 (ca + 500000000)) 29 (UInt64.ofNat p.length + 1) = c2
  have ef : effect O (s.mem, c) [.cp 0x1310000 0x1A00000 (UInt64.ofNat p.length), .pk (0x1A00000 + UInt64.ofNat p.length) 10, .ce 28 0, .ce 27 500000, .ce 26 999, .ce 11 (ca + 500000000), .ce 29 (UInt64.ofNat p.length + 1)] = (w2, c2) := by
    rw [effect, Act.on, lP, lD, a1, hpt, effect, Act.on, a2, ← hw, ← hc]; rfl
  obtain ⟨m, hm, s2, g1, g2, g3⟩ := run_part (d := s.drawn) R [.cp 0x1310000 0x1A00000 (UInt64.ofNat p.length), .pk (0x1A00000 + UInt64.ofNat p.length) 10, .ce 28 0, .ce 27 500000, .ce 26 999, .ce 11 (ca + 500000000), .ce 29 (UInt64.ofNat p.length + 1)] H
    ⟨.inl (by rw [lD]; decide), fun _ => ⟨.inl (by rw [a2]; simp only [CELLS, TOD]; omega), fun _ => ⟨by show UInt64.toNat 28 < 48; decide, fun _ => ⟨by show UInt64.toNat 27 < 48; decide, fun _ => ⟨by show UInt64.toNat 26 < 48; decide, fun _ => ⟨by show UInt64.toNat 11 < 48; decide, fun _ => ⟨by show UInt64.toNat 29 < 48; decide, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
    x 18 0x1A00000 256 (by decide) (by decide) (.inr (by decide)) (.inr (.inr (by decide))) hr
  rw [ef] at g1 g2; dsimp only at g1 g2
  have X : ∀ i, 2097152 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → i < TOD ∨ TOD + 512 ≤ i → s2.mem i = s.mem i := fun i i0 i1 i2 => by
    rw [g2.at i i0 i1, ← hw, write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by omega)]
  have E : slice s2.mem TOD (enc [p]).length = enc [p] := by
    have l1 : (enc [p]).length = p.length + 1 := by rw [ne]; simp
    rw [slice_congr (w := w2) fun i i1 i2 => g2.at i (by simp only [TOD] at i1; omega) (.inr (by simp only [TOD, CELLS] at *; omega)), l1, ← hw]
    repeat rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS, TOD]; omega))]
    rw [slice_append, slice_other _ _ _ _ _ (.inl (by omega)), slice_write, ne]
    have := slice_part (write s.mem TOD p) (TOD + p.length) 0 1 (word 10) (by decide); rw [Nat.add_zero] at this; rw [this]; rfl
  have vv : slice w2 (UInt64.toNat 0x1A00000) (UInt64.toNat 256) = slice s2.mem TOD 256 := (slice_congr fun i i1 i2 => g2.at i (Nat.le_trans (by decide) i1) (.inr (Nat.le_trans (by decide) i1))).symm
  rw [vv] at g1
  have cc : ∀ j, j ∉ [4, 11, 26, 27, 28, 29] → set c2 4 18 j = c j := fun j hj => by
    rw [← hc, set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide)]
  have rm := D.room
  refine ⟨m, hm, s2, _, g3, g1, ⟨D.fixed.stay K hv ⟨fun i hi => X i (by simp only [HED, FONT] at hi; omega) (by simp only [HED, FONT, SEC, EV, CELLS] at *; omega) (by simp only [HED, FONT, SEC, EV, TOD] at *; omega), fun j hj => cc j (by revert j; decide)⟩, by rw [cc 7 (by decide)]; exact D.long, rm, ?_, by rw [cc 9 (by decide)]; exact D.nine, by rw [← hc]; simp [set],
    D.rel.stay fun i i1 _ => X i (by simp only [CACHE] at i1; omega) (.inr (by simp only [CACHE, CELLS] at *; omega)) (.inr (by simp only [CACHE, TOD] at *; omega))⟩, ⟨set_same .., by rw [← hc]; simp [set], ?_, by rw [← hc]; simp [set], ?_, ?_, E, rfl, rfl⟩, cc 32 (by decide)⟩
  · rw [slice_congr (w := s.mem) fun i i1 _ => X i (by simp only [ST] at i1; omega) (.inr (by simp only [ST, CELLS] at *; omega)) (.inl (by simp only [ST, TOD] at *; omega))]; exact D.state
  · rw [← hc, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), set_same]; simp only [UInt64.reduceToNat]
  · rw [← hc, set_other _ _ _ _ (by decide), set_same, UInt64.toNat_add, np, ne]; simp; omega
  · rw [cc 10 (by decide)]; exact h10
end Base
