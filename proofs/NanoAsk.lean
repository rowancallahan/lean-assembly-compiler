-- SPDX-License-Identifier: GPL-2.0-only
import NanoWay
/-! # nano = Lean, 28: the last sectors are asked for, and the last round begins -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
attribute [local irreducible] Change.look Change.plan1 Change.load Change.out Change.okay Change.tAB Change.seen Change.tree Change.dir Change.nums Change.came Change.clear Change.sum Change.chosen
/-- `ask`: the next round is the last one, and it has the four sectors. The operation may have become another one, with the same names -/
theorem ask_out (B : Base n D V op) {op0 : Op} (len : op0.path.length = op.path.length) (three : op.code = 3 ↔ op0.code = 3) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op0 N)
    {b : Buf} (bl : b.length = 64 + V.top) (cb : Const' n D V op (nb b)) (Sb : Small b) (h : Change.m x = Change.ask x b) {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) :
    ∃ x' N' marks', St x' N' op.names [] marks' (tabOf D V) ([N' 19, N' 34, N' 41, N' 54].flatMap D) ∧ N' 0 = 5 ∧ (∀ j < 64, j ≠ 0 → j ≠ 15 → N' j = nb b j) ∧ Const' n D V op N' ∧ x'.length < 2 ^ 21 ∧ Run k x' := by
  have tp := B.checked.top; have per := B.per
  unfold Change.ask at h
  generalize hf : bset (bset b 0 5) 15 0 = f at h
  have fl : f.length = 64 + V.top := by rw [← hf]; simp only [set_len, bl]
  have fk : ∀ j, j ≠ 0 → j ≠ 15 → nb f j = nb b j := fun j h1 h2 => by rw [← hf, nb_other _ (by simpa using h2), nb_other _ (by simpa using h1)]
  have f0 : nb f 0 = 5 := by rw [← hf]; simp [nbs, set_len, bl]
  have f15 : nb f 15 = 0 := by rw [← hf]; simp [nbs, set_len, bl]
  have n3 : ∀ i ∈ fixed, i ≠ 0 ∧ i ≠ 15 ∧ i < 64 := by decide
  have cf : Const' n D V op (nb f) := fun i hi => by show (if i = 17 then 0 else nb f i) = _; rw [fk i (n3 i hi).1 (n3 i hi).2.1]; exact cb i hi
  have cv := cf.val; have cN' := cN.val
  have s3 : nb f 3 = op.path.length := cv.2.2.1; have s9 : nb f 9 = V.top := cv.2.2.2.2.2.2.2.2.1; have s11 : nb f 11 = (V.top + 127) / 128 := cv.2.2.2.2.2.2.2.2.2.2.1; have s47 : nb f 47 = op.code := cv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have O : Outs V f N (UInt64.toNat 0) := by
    refine ⟨by rw [fl]; rfl, by decide, by rw [f0]; decide, by rw [s3, cN'.2.2.1, len], ?_, f15, s9, by rw [s11, cN'.2.2.2.2.2.2.2.2.2.2.1], cv.2.2.2.1, cv.2.2.2.2.2.2.2.1, fun _ => rfl, fun h => absurd f0 h, fun _ => ?_⟩
    · rw [s47, cN'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ⟨Nat.lt_trans (code_lt op) (by decide), three⟩
    · rw [fk 19 (by decide) (by decide), fk 34 (by decide) (by decide), fk 41 (by decide) (by decide), fk 54 (by decide) (by decide)]
      exact ⟨Sb.all _ (by decide), Sb.all _ (by decide), Sb.all _ (by decide), Sb.all _ (by decide)⟩
  obtain ⟨S', R⟩ := out_next tp per S hx (by have := names_low B.sent; omega) O h h'
  have o : ∀ j < 64, j ≠ 0 → j ≠ 15 → ofBuf f j = nb b j := fun j h h1 h2 => by unfold ofBuf; rw [fk j h1 h2]; exact Nat.mod_eq_of_lt (Sb.all j h)
  have ro : readsOf V f (UInt64.toNat 0) = [ofBuf f 19, ofBuf f 34, ofBuf f 41, ofBuf f 54] := by
    unfold readsOf; rw [if_pos f0, o 19 (by decide) (by decide) (by decide), o 34 (by decide) (by decide) (by decide), o 41 (by decide) (by decide) (by decide), o 54 (by decide) (by decide) (by decide), fk 19 (by decide) (by decide), fk 34 (by decide) (by decide), fk 41 (by decide) (by decide), fk 54 (by decide) (by decide)]
  rw [ro, show listOf V f (UInt64.toNat 0) = [] from rfl] at S' R
  have mo : (marksOf V f).length = V.top := by simp [marksOf]
  exact ⟨_, _, _, S', by unfold ofBuf; rw [f0], o, cf.low B.low, S'.short B (by simp) (by omega) (by rw [flat_len B.full]; simp), R⟩
theorem Spots.any {X p h u1 u2} (S : Spots X p h u1 u2) : Spots X p h (if p.2 < h then u1 else 0) (if p.2 + 16 < h then u2 else 0) := by
  obtain ⟨R, e, c⟩ := S.back'; refine ⟨R, e, ?_⟩
  by_cases q : p.2 < h
  · rw [if_pos q]; obtain ⟨R', c1, c2, c3⟩ := c.resolve_left (by omega)
    refine .inr ⟨R', c1, c2, ?_⟩; by_cases q2 : p.2 + 16 < h
    · rw [if_pos q2]; exact c3
    · exact .inl (by omega)
  · exact .inl (by omega)
/-- what the numbers say of the entry `s`, behind the places `X` of its directory -/
structure OneB (D : Disk) (V : Vol) (a : Name) (i t : Nat) (s : Slot) (X : List (Nat × Nat)) (N : Nat → Nat) : Prop where
  b16 : N 16 = i
  b18 : N 18 = 1
  at' : N 19 = s.sector ∧ N 20 = s.at' ∧ N 21 = cluster s.e ∧ N 22 = le s.e 28 4
  b49 : N 49 = run' D a X
  up : N 57 = if t = V.root then 0 else t
/-- **The last round, for a name that is there** -/
theorem one_ends (B : Base n D V op) {N : Nat → Nat} {marks : List UInt8} (S : St x N op.names [] marks (tabOf D V) ([N 19, N 34, N 41, N 54].flatMap D)) (N0 : N 0 = 5) (cN : Const' n D V op N) (hx : x.length < 2 ^ 21) {i t : Nat} (hi : i + 1 = op.path.length)
    {mine : List Nat} {f : Option (Slot × Nat)} (b16 : N 16 = i) (b17 : f.isSome = true → N 17 = 0) (b18 : N 18 = if f.isSome then 1 else 0) (up : N 57 = if t = V.root then 0 else t)
    (one : ∀ s j, f = some (s, j) → ∃ X Y, j = X.length ∧ s = slotOf D (s.sector, s.at') ∧ places V mine = X ++ (s.sector, s.at') :: Y ∧ OneB D V (op.path.getD i []) i t s X N ∧ (op.code = 2 ∨ op.code = 3 ∨ op.code = 5 → Spots X (s.sector, s.at') (min 20 (N 49)) (N 34) (N 54)))
    (none' : f = none → Place x D V mine (op.path.getD i [])) : Ends x n D V op ⟨op.path.getD i [], t, mine, f⟩ := by
  have hx' : x.length < 2 ^ 42 := by omega
  have g : ∀ {j : UInt64}, j.toNat < 64 → nr x j = N j.toNat := fun h => S.nr hx' h
  have cv := cN.val; have few := B.sent.few
  have q0 : (256 + 11 * Change.g x 16).toNat = 256 + 11 * i := by
    have : (Change.g x 16).toNat = i := (S.nr hx' (i := 16) (by decide)).trans b16
    rw [UInt64.toNat_add, UInt64.toNat_mul, this]; simp only [UInt64.reduceToNat]; omega
  have Nm := names_in' B S hx' cN (i := i) (by omega) q0
  have A := S.at_rest; rw [← (S.places hx').2.2.2.2] at A
  have an := (ans_ge x).2; have hD := B.full
  have F : ([N 19, N 34, N 41, N 54].flatMap D) = D (N 19) ++ (D (N 34) ++ (D (N 41) ++ D (N 54))) := by simp
  rw [F] at A; have Al := A.1; simp only [List.length_append, hD (N 19), hD (N 34), hD (N 41), hD (N 54)] at Al
  have len : (D (N 19) ++ (D (N 34) ++ (D (N 41) ++ D (N 54)))).length = 2048 := by simp only [List.length_append, hD (N 19), hD (N 34), hD (N 41), hD (N 54)]
  have ad : ∀ (v : UInt64), v.toNat < 4096 → (Change.ans x + v).toNat = (Change.ans x).toNat + v.toNat := fun v h => by rw [UInt64.toNat_add]; omega
  have s1 := A.sub 0 512 (by omega); have s2 := A.sub 512 512 (by omega); have s3 := A.sub 1024 512 (by omega); have s4 := A.sub 1536 512 (by omega)
  rw [List.drop_zero, List.take_left' (hD _)] at s1
  rw [List.drop_left' (hD _), List.take_left' (hD _)] at s2
  rw [show 1024 = 512 + 512 from rfl, ← List.drop_drop, List.drop_left' (hD _), List.drop_left' (hD _), List.take_left' (hD _)] at s3
  rw [show 1536 = 512 + (512 + 512) from rfl, ← List.drop_drop, List.drop_left' (hD _), ← List.drop_drop, List.drop_left' (hD _), List.drop_left' (hD _), List.take_of_length_le (by rw [hD]; exact Nat.le_refl _)] at s4
  refine ⟨B.view' S hx cN, ⟨by rw [g (j := 19) (by decide)]; exact s1, by rw [g (j := 34) (by decide), ad _ (by decide)]; exact s2, by rw [g (j := 41) (by decide), ad _ (by decide)]; exact s3, by rw [g (j := 54) (by decide), ad _ (by decide)]; exact s4, (g (j := 41) (by decide)).trans cv.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    (g (j := 0) (by decide)).trans N0, (g (j := 47) (by decide)).trans cv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (g (j := 2) (by decide)).trans cv.2.1,
    ⟨(g (j := 44) (by decide)).trans cv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (g (j := 45) (by decide)).trans cv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (g (j := 46) (by decide)).trans cv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, Nm.here, fun p q e => ?_, (g (j := 57) (by decide)).trans up, (g (j := 18) (by decide)).trans b18, fun s j e => ?_, fun s j e cd => ?_, none'⟩
  · rcases Nm.other with ⟨h, _⟩ | ⟨c, h, _, _, h4⟩
    · subst e; cases h
    · subst e; injection h with h; subst h; exact h4
  · obtain ⟨X, Y, _, _, pl, O, _⟩ := one s j e
    have p16 : s.at' < 16 := (places_mem.1 (show (s.sector, s.at') ∈ places V mine by rw [pl]; simp)).2
    rw [g (j := 19) (by decide), g (j := 20) (by decide), g (j := 21) (by decide), g (j := 22) (by decide), g (j := 17) (by decide)]
    exact ⟨by rw [show N (UInt64.toNat 19) = _ from O.at'.1, show N (UInt64.toNat 20) = _ from O.at'.2.1], by rw [show N (UInt64.toNat 20) = _ from O.at'.2.1]; exact p16, O.at'.2.2.1, O.at'.2.2.2, b17 (by subst e; rfl)⟩
  · obtain ⟨X, Y, jl, _, pl, O, sp⟩ := one s j e
    rw [g (j := 49) (by decide), g (j := 34) (by decide), g (j := 54) (by decide)]
    refine ⟨?_, fun X' p' Y' e1 e2 => ?_⟩
    · rw [show N (UInt64.toNat 49) = _ from O.b49]; dsimp only; rw [slots_map, pl, List.map_append, List.take_left' (by rw [List.length_map, jl])]
      unfold run'; rw [← List.map_reverse, List.takeWhile_map, List.length_map]; rfl
    · dsimp only at e1; rw [pl] at e1; obtain ⟨e3, e4⟩ := List.append_inj e1 (by omega); injection e4 with e4 _
      subst e3; subst e4; exact sp cd
end Files
