-- SPDX-License-Identifier: GPL-2.0-only
import NanoNext
/-! # nano = Lean, 19: the rounds that look at the whole tree -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
/-- the numbers that never change before the last round -/
def fixed : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 41, 44, 45, 46, 47, 56]
def Const (n : Nat) (D : Disk) (V : Vol) (op : Op) (f : Nat → Nat) : Prop := ∀ i ∈ fixed, f i = second n D V op i
/-- the sectors of the table -/
def tabOf (D : Disk) (V : Vol) : List UInt8 := (List.range' V.table ((V.top + 127) / 128)).flatMap D
theorem Const.ref : Const n D V op (second n D V op) := fun _ _ => rfl
theorem Const.val {f : Nat → Nat} (c : Const n D V op f) : f 1 = n ∧ f 2 = op.data.length ∧ f 3 = op.path.length ∧ f 4 = V.per ∧ f 5 = V.table ∧ f 6 = le (D 0) 16 1 ∧ f 7 = le (D 0) 36 4 ∧ f 8 = V.data ∧ f 9 = V.top ∧ f 10 = V.root ∧ f 11 = (V.top + 127) / 128 ∧ f 17 = 0 ∧
    f 41 = (if le (D 0) 48 2 < V.table then le (D 0) 48 2 else 0) ∧ f 44 = 0 ∧ f 45 = 0 ∧ f 46 = 0 ∧ f 47 = op.code :=
  ⟨c 1 (by decide), c 2 (by decide), c 3 (by decide), c 4 (by decide), c 5 (by decide), c 6 (by decide), c 7 (by decide), c 8 (by decide), c 9 (by decide), c 10 (by decide), c 11 (by decide), c 17 (by decide), c 41 (by decide), c 44 (by decide), c 45 (by decide), c 46 (by decide), c 47 (by decide)⟩
theorem Const.low {f : Nat → Nat} (c : Const n D V op f) (l : ∀ i ∈ fixed, second n D V op i < 2 ^ 32) : Const n D V op fun i => f i % 2 ^ 32 := fun i h => by show f i % _ = _; rw [c i h, Nat.mod_eq_of_lt (l i h)]
/-- what is known about the volume and the operation in all rounds -/
structure Base (n : Nat) (D : Disk) (V : Vol) (op : Op) : Prop where
  full : Full D
  sent : Sent n op
  checked : Checked n D V
  low : ∀ i ∈ fixed, second n D V op i < 2 ^ 32
  size : op.code = 0 → op.data.length ≤ most
namespace Base
variable (B : Base n D V op)
include B
theorem per : V.per ≤ 128 := vol_per B.checked.vol
theorem fits : Fits n D V := B.checked.fits B.full
theorem tab_len : (tabOf D V).length = 512 * ((V.top + 127) / 128) := (flat_blocks B.full _ _).1
/-- the state shows the volume -/
theorem view {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (c : Const n D V op N) : View x n D V := by
  have hx' : x.length < 2 ^ 42 := by omega
  have g := fun i h => S.nr hx' (i := i) h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c17, c41, _⟩ := c.val
  refine ⟨B.fits, hx, B.sent.range, B.checked.top, (g 4 (by decide)).trans c4, (g 5 (by decide)).trans c5, (g 6 (by decide)).trans c6, B.checked.copies, (g 7 (by decide)).trans c7, (g 8 (by decide)).trans c8, (g 9 (by decide)).trans c9, (g 11 (by decide)).trans c11, ?_⟩
  have := S.at_table; rw [← (S.places hx').2.2.2.1] at this; exact this
end Base
/-- the state of a round, with the length of its parts -/
theorem St.short {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (B : Base n D V op) (S : St x N op.names list marks (tabOf D V) rest) (l : list.length ≤ 1024) (m : marks.length ≤ 65536) (r : rest.length ≤ 2 ^ 20) : x.length < 2 ^ 21 := by
  have := S.length; have := names_low B.sent; have := B.tab_len; have := B.checked.top; omega
/-! ## The state comes into a buffer -/
theorem marks_eq (hx : x.length < 2 ^ 42) (m : Nat) : ∀ (p e : UInt64) (l : List UInt8) (b : Buf), At x p.toNat l → e.toNat = p.toNat + l.length → l.length ≤ m → Change.marks m x p e b = b ++ l.map (·.toUInt64) := by
  induction m with
  | zero => intro p e l b _ _ h; have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; simp [Change.marks]
  | succ m ih =>
    intro p e l b a h k; have := a.1; unfold Change.marks; cases l with
    | nil => rw [if_neg (by rw [Fat.lt', h]; simp)]; simp
    | cons c l =>
      rw [List.length_cons] at *
      rw [if_pos (by rw [Fat.lt', h]; omega)]
      have p1 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have q := Fat.At.byte a hx 0 (by simp); rw [UInt64.add_zero] at q
      have s := a.sub 1 l.length (by simp; omega)
      rw [ih (p + 1) e l _ (by rw [p1]; simpa using s) (by omega) (by omega), q]; simp [bpush]
/-- the buffer of a state: the same numbers, and the marks -/
theorem load_eq {N : Nat → Nat} {names : List UInt8} {list : List Nat} {marks tab rest : List UInt8} (S : St x N names list marks tab rest) (hx : x.length < 2 ^ 42) (n0 : N 0 ≠ 2) (tp : N 9 ≤ 65536) :
    (Change.load x).length = 64 + N 9 ∧ (∀ i < 64, nb (Change.load x) i = N i) ∧ ∀ c < N 9, nb (Change.load x) (64 + c) = (marks.getD c 0).toNat := by
  have ml := S.marked; rw [if_neg n0] at ml; have len := S.length
  have pm := (S.places hx).2.2.1; have A := S.at_marks; rw [← pm] at A
  have g9 : (Change.g x 9).toNat = N 9 := S.nr hx (i := 9) (by decide)
  have e : Change.load x = Change.nums 64 x 0 bnew ++ marks.map (·.toUInt64) := by
    unfold Change.load; exact marks_eq hx 65536 _ _ marks _ A (by rw [UInt64.toNat_add, g9, pm]; omega) (by omega)
  have nl := nums_len x
  refine ⟨by rw [e, List.length_append, nl, List.length_map, ml], fun i hi => ?_, fun c hc => ?_⟩
  · have e1 : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat']; omega
    rw [e, nb_nums _ _ _ hi, S.nr hx (by rw [e1]; exact hi), e1]
  · rw [e]; unfold nb; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), nl, Nat.add_sub_cancel_left, List.getElem?_map, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]; simp
theorem Walk.alike {b b' : Buf} {L o G Z Q} (W : Walk D V b L o G Z Q) (l : 64 + V.top ≤ b'.length) (h : ∀ i ∈ [4, 9, 12, 13, 14, 43], nb b' i = nb b i) (h' : ∀ c < V.top, nb b' (64 + c) = nb b (64 + c)) : Walk D V b' L o G Z Q := by
  have k : ∀ i ∈ [4, 9, 12, 13, 14, 43], nb b' i = nb b i := h
  refine ⟨⟨l, fun c hc => by rw [h' _ hc]; exact W.marks.mark c hc⟩, by rw [k 9 (by decide)]; exact W.top, by rw [k 4 (by decide)]; exact W.per, W.once, W.okay, W.owed, W.kin, by rw [k 43 (by decide)]; exact W.low, W.full, by rw [k 13 (by decide)]; exact W.front, by rw [k 12 (by decide), k 14 (by decide)]; exact W.chain, by rw [k 12 (by decide), k 14 (by decide), k 43 (by decide), k 13 (by decide)]; exact W.small⟩
/-! ## One round of the walk -/
/-- the state between two of these rounds -/
structure Trees (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) : Prop where
  ex : ∃ N list marks L o G Z Q, St x N op.names list marks (tabOf D V) ((list.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D) ∧ N 0 = 3 ∧ Const n D V op N ∧ list ≠ [] ∧ list.length * V.per ≤ 512 ∧
    Walk D V (Change.load x) L o G Z Q ∧ list = waits o ++ G.flatMap flagged
theorem div_per (B : Base n D V op) : 512 / V.per ≠ 0 ∧ 512 / V.per * V.per ≤ 512 := by
  have := B.per; have pos := B.fits.per; exact ⟨fun h => by have := (Nat.div_eq_zero_iff).1 h; omega, Nat.div_mul_le_self _ _⟩
attribute [local irreducible] Change.look Change.plan Change.load Change.out Change.okay Change.tAB Change.seen
/-- **What `tree` does**: it asks for more clusters, or the disk is sound and the path begins -/
theorem tree_next (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N)
    {b : Buf} {L o Z Q} (W : Walk D V b L o [] Z Q) (w : waits o = []) (bl : b.length = 64 + V.top) (cb : Const n D V op (nb b)) (h : Change.m x = Change.tree x (Change.tAB x) b) {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) :
    (∃ x', Trees x' n D V op ∧ Run k x') ∨
    (sound n D V = true ∧ op.path ≠ [] ∧ Change.okay 256 x 256 (Change.bat x) ≠ 0 ∧ ∃ d : Buf, d.length = 64 + V.top ∧ Const n D V op (nb d) ∧ Change.m x = Change.look x (Change.tAB x) 0 (Change.g x 10) d) := by
  have hx' : x.length < 2 ^ 42 := by omega
  have Vw := B.view S hx cN; have tp := B.checked.top; have per := B.per
  obtain ⟨dp0, dp1⟩ := div_per B
  have n3 : ∀ i ∈ fixed, i ≠ 0 ∧ i ≠ 12 ∧ i ≠ 14 ∧ i ≠ 43 ∧ i ≠ 15 ∧ i < 64 := by decide
  have W0 : Walk D V (bset b 0 3) L o [] Z Q := W.alike (by rw [set_len]; omega) (fun i hi => nb_other _ (by rintro rfl; revert hi; decide) _) fun c _ => nb_other _ (by simp only [UInt64.reduceToNat]; omega) _
  have T0 : Tail V (bset b 0 3) [] := ⟨by rw [set_len]; exact bl, fun j hj => by simp at hj⟩
  have g4 : (bget b 4).toNat = V.per := cb.val.2.2.2.1
  have kd : (512 / bget b 4).toNat = 512 / V.per := by rw [UInt64.toNat_div, g4]; rfl
  unfold Change.tree at h; dsimp only at h
  rcases plan_walk Vw 2048 (512 / bget b 4) _ _ _ _ _ _ _ W0 T0 (by rw [w]; rfl) with a | ⟨o', G', Z', todo, W1, T1, e1, l1, _, end', st⟩
  · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact a.1)] at h; exact absurd h' (stop_not h (by decide))
  generalize Change.plan 2048 x (Change.tAB x) (512 / bget b 4) (bset b 0 3) = d at h W1 T1 end' st
  rw [List.length_nil, Nat.zero_add, kd] at l1
  by_cases b40 : bget d 40 == 1
  · rw [if_pos b40] at h; exact absurd h' (stop_not h (by decide))
  rw [if_neg b40] at h
  have cd : Const n D V op (nb d) := fun i hi => by
    obtain ⟨a, c, e, f, _, g⟩ := n3 i hi; rw [st i g c e f, nb_other _ (by simpa using a)]; exact cb i hi
  have d0 : nb d 0 = 3 := by rw [st 0 (by decide) (by decide) (by decide) (by decide)]; exact num_set b 0 3 (by simp only [UInt64.reduceToNat]; omega)
  have td : todo.length ≤ 512 := by have := Nat.div_le_self 512 V.per; omega
  have ll : (bsize d - 64 - bget d 9).toNat = todo.length := by
    have s : (bsize d).toNat = 64 + V.top + todo.length := by unfold bsize; rw [T1.long, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have g9 : (bget d 9).toNat = V.top := W1.top
    have s1 : (bsize d - 64).toNat = V.top + todo.length := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s]; simp only [UInt64.reduceToNat]; omega), s]; simp only [UInt64.reduceToNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s1, g9]; omega), s1, g9]; omega
  generalize bsize d - 64 - bget d 9 = l at h ll
  by_cases l0 : todo = []
  · right; subst l0
    rw [if_pos (by rw [beq_iff_eq, u64_nat, ll]; rfl)] at h
    obtain ⟨z12, z⟩ := end' (.inl (by decide)) (by rw [kd]; exact dp0) rfl
    subst z
    have e := List.append_eq_nil_iff.1 e1.symm; have g0 := flat_nil W1.full e.2; subst g0
    have so := W1.sound B.checked e.1 z12
    have g3 : (Change.g x 3).toNat = op.path.length := (S.nr hx' (i := 3) (by decide)).trans cN.val.2.2.1
    split at h
    · exact absurd h' (stop_not h (by decide))
    rename_i p0; rw [beq_iff_eq, u64_nat, g3] at p0
    split at h
    · exact absurd h' (stop_not h (by decide))
    rename_i f0; exact ⟨so, fun q => p0 (by rw [q]; rfl), by simpa using f0, d, by have := T1.long; simpa using this, cd, h⟩
  · left; have tl := List.length_pos_iff.2 l0
    rw [if_neg (by rw [beq_iff_eq, u64_nat, ll]; simp only [UInt64.reduceToNat]; omega)] at h
    have dl := T1.long
    have k15 : ∀ i, i ≠ 15 → nb (bset d 15 l) i = nb d i := fun i hi => nb_other _ (by simpa using hi) _
    have v15 : nb (bset d 15 l) 15 = todo.length := (num_set d 15 l (by simp only [UInt64.reduceToNat]; omega)).trans ll
    have c15 : Const n D V op (nb (bset d 15 l)) := fun i hi => by rw [k15 i (n3 i hi).2.2.2.2.1]; exact cd i hi
    have cv := c15.val; have cN' := cN.val
    have item : ∀ j < todo.length, nb (bset d 15 l) (64 + V.top + j) = todo.getD j 0 := fun j hj => by rw [k15 _ (by omega)]; exact T1.item j hj
    -- the clusters in the list
    have good : ∀ a ∈ todo, a < 2 ^ 32 ∧ ok V (low31 a) := fun a m => by
      have tp2 := tp; rw [e1] at m; rcases List.mem_append.1 m with m | m
      · have := W1.okay a (by
          cases o' with
          | none => cases m
          | some f => have m : a ∈ f.T := m; simp [used, m])
        have q := this.2; rw [show low31 a = a by unfold low31; omega]; exact ⟨by omega, this⟩
      · obtain ⟨g, g1, g2⟩ := List.mem_flatMap.1 m
        obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil (W1.full g g1)
        have oc : ∀ c' ∈ c :: t, ok V c' := fun c' mc => W1.okay c' (by simp only [List.mem_append]; exact .inl (.inr (List.mem_flatten.2 ⟨_, g1, mc⟩)))
        rcases List.mem_cons.1 g2 with e | g2
        · have o1 := oc c (by simp); have q := o1.2; rw [e, show low31 (c + 2 ^ 31) = c by unfold low31; omega]; exact ⟨by omega, o1⟩
        · have o1 := oc a (by simp [g2]); have q := o1.2; rw [show low31 a = a by unfold low31; omega]; exact ⟨by omega, o1⟩
    have O : Outs V (bset d 15 l) N l.toNat := by
      refine ⟨by rw [set_len, ll]; exact dl, by omega, by rw [k15 0 (by decide), d0]; decide, by rw [cv.2.2.1, cN'.2.2.1], ?_, by rw [v15, ll], cv.2.2.2.2.2.2.2.2.1, by rw [cv.2.2.2.2.2.2.2.2.2.2.1, cN'.2.2.2.2.2.2.2.2.2.2.1], cv.2.2.2.1, cv.2.2.2.2.2.2.2.1, fun h5 => ?_, fun _ j hj => ?_, fun h5 => ?_⟩
      · rw [cv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, cN'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ⟨Nat.lt_trans (code_lt op) (by decide), Iff.rfl⟩
      · rw [k15 0 (by decide), d0] at h5; cases h5
      · rw [ll] at hj; rw [item j hj]
        have m : todo.getD j 0 ∈ todo := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        obtain ⟨g1, g2⟩ := good _ m; have en := B.fits.end' _ g2; have rn := B.sent.range; have q := g2.2
        exact ⟨g1, g2.1, by omega, by omega⟩
      · rw [k15 0 (by decide), d0] at h5; cases h5
    obtain ⟨S', R⟩ := out_next tp per S hx (by have := names_low B.sent; omega) O h h'
    have lo : listOf V (bset d 15 l) l.toNat = todo := by
      unfold listOf; rw [ll]; apply List.ext_getElem (by simp); intro j a1 a2
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]; rw [item j a2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a2]
      exact Nat.mod_eq_of_lt (good _ (List.getElem_mem a2)).1
    have ro : readsOf V (bset d 15 l) l.toNat = todo.flatMap fun a => List.range' (first V (low31 a)) V.per := by unfold readsOf; rw [if_neg (by rw [k15 0 (by decide), d0]; decide), lo]
    rw [lo, ro] at S' R
    refine ⟨_, ⟨ofBuf (bset d 15 l), todo, marksOf V (bset d 15 l), L, o', G', Z', Q, S', ?_, ?_, l0, Nat.le_trans (Nat.mul_le_mul_right _ l1) dp1, ?_, e1⟩, R⟩
    · unfold ofBuf; rw [k15 0 (by decide), d0]
    · exact c15.low B.low
    · -- the marks come back
      have o9 : ofBuf (bset d 15 l) 9 = V.top := by unfold ofBuf; rw [cv.2.2.2.2.2.2.2.2.1]; omega
      have nl := names_low B.sent; have tb := B.tab_len
      have fl : ((todo.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D).length ≤ 512 * 512 := by
        rw [flat_len B.full]
        have : (todo.flatMap fun a => List.range' (first V (low31 a)) V.per).length = todo.length * V.per := by
          generalize todo = t; induction t with
          | nil => simp
          | cons a t ih => rw [List.flatMap_cons, List.length_append, ih, List.length_range', List.length_cons, Nat.succ_mul]; omega
        rw [this]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ l1) dp1)
      have mo : (marksOf V (bset d 15 l)).length = V.top := by simp [marksOf]
      have sl := S'.length
      obtain ⟨q1, q2, q3⟩ := load_eq S' (by omega) (by unfold ofBuf; rw [k15 0 (by decide), d0]; decide) (by rw [o9]; exact tp)
      rw [o9] at q1 q3
      refine W1.alike (by omega) (fun i hi => ?_) fun c hc => ?_
      · have i64 : i < 64 ∧ i ≠ 15 := by revert hi; revert i; decide
        rw [q2 i i64.1]; unfold ofBuf; rw [k15 i i64.2, Nat.mod_eq_of_lt]
        have s := W1.small; have t := W1.top; have p := W1.per
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with e | e | e | e | e | e <;> subst e <;> omega
      · rw [q3 c hc]; unfold marksOf
        have : ((List.range' 64 V.top).map fun j => ((bset d 15 l).getD j 0).toUInt8).getD c 0 = ((bset d 15 l).getD (64 + c) 0).toUInt8 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hc]; simp
        rw [this, UInt64.toNat_toUInt8]
        show nb (bset d 15 l) (64 + c) % 256 = _
        rw [k15 _ (by omega), W1.marks.mark c hc]; split
        · rfl
        · split <;> rfl
end Files
