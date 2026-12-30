-- SPDX-License-Identifier: GPL-2.0-only
import NanoLeft
/-! # nano = Lean, 30: the rounds of `rmdir`, and `ask2` -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
/-- the entry `s` with the last name stands at the end of `X` in its directory `mine`, and nowhere else -/
structure Stands (D : Disk) (V : Vol) (op : Op) (i : Nat) (mine : List Nat) (s : Slot) (X : List (Nat × Nat)) : Prop where
  last : i + 1 = op.path.length
  slot : s = slotOf D (s.sector, s.at')
  at' : ∃ Y, places V mine = X ++ (s.sector, s.at') :: Y
/-- the numbers of a buffer say where it is -/
structure Knows' (D : Disk) (V : Vol) (op : Op) (i t : Nat) (s : Slot) (X : List (Nat × Nat)) (b : Buf) : Prop where
  one : OneB D V (op.path.getD i []) i t s X (nb b)
  spots : ∀ h ≤ X.length, Spots X (s.sector, s.at') h (nb b 53) (nb b 54)
def kept' : List Nat := [16, 18, 19, 20, 21, 22, 49, 53, 54, 57]
theorem Knows'.same {i t s X b b'} (K : Knows' D V op i t s X b) (e : ∀ j ∈ kept', nb b' j = nb b j) : Knows' D V op i t s X b' :=
  ⟨⟨(e 16 (by decide)).trans K.one.b16, (e 18 (by decide)).trans K.one.b18, by rw [e 19 (by decide), e 20 (by decide), e 21 (by decide), e 22 (by decide)]; exact K.one.at', (e 49 (by decide)).trans K.one.b49, (e 57 (by decide)).trans K.one.up⟩,
    by rw [e 53 (by decide), e 54 (by decide)]; exact K.spots⟩
/-- a buffer in front of the last question -/
structure Ready (n : Nat) (D : Disk) (V : Vol) (op : Op) (b : Buf) : Prop where
  long : b.length = 64 + V.top
  nums : Const n D V op (nb b)
  lows : Small b
theorem Ready.set {b : Buf} (R : Ready n D V op b) {i v : UInt64} (hi : i.toNat ∉ fixed) (hv : v.toNat < 2 ^ 32) : Ready n D V op (bset b i v) :=
  ⟨by rw [set_len]; exact R.long, fun j hj => by rw [nb_other _ (by rintro rfl; exact hi hj)]; exact R.nums j hj, R.lows.set _ hv⟩
/-- `ask` for an entry that is there -/
theorem ask_one (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N)
    {i t : Nat} {mine : List Nat} {s : Slot} {X : List (Nat × Nat)} (H : Stands D V op i mine s X) {b : Buf} (R : Ready n D V op b) (one : OneB D V (op.path.getD i []) i t s X (nb b))
    (sp : op.code = 2 ∨ op.code = 3 ∨ op.code = 5 → Spots X (s.sector, s.at') (min 20 (nb b 49)) (nb b 34) (nb b 54)) (h : Change.m x = Change.ask x b) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some r) :
    ∃ x', Ends x' n D V op ⟨op.path.getD i [], t, mine, some (s, X.length)⟩ ∧ rounds Change.m D data k x' = some r := by
  obtain ⟨x', N', marks', S', n0, e, cN', hx2, r'⟩ := ask_out B S hx cN R.long R.nums.but R.lows h h'
  obtain ⟨Y, pl⟩ := H.at'
  refine ⟨x', one_ends B S' n0 cN' hx2 H.last (by rw [e 16 (by decide) (by decide) (by decide)]; exact one.b16) (fun _ => by rw [e 17 (by decide) (by decide) (by decide)]; exact R.nums.val.2.2.2.2.2.2.2.2.2.2.2.1) (by rw [e 18 (by decide) (by decide) (by decide)]; exact one.b18) (by rw [e 57 (by decide) (by decide) (by decide)]; exact one.up) (fun s' j q => ?_) (fun q => by cases q), r'⟩
  injection q with q; injection q with q1 q2; subst q1; subst q2
  refine ⟨X, Y, rfl, H.slot, pl, ⟨by rw [e 16 (by decide) (by decide) (by decide)]; exact one.b16, by rw [e 18 (by decide) (by decide) (by decide)]; exact one.b18, ?_, by rw [e 49 (by decide) (by decide) (by decide)]; exact one.b49, by rw [e 57 (by decide) (by decide) (by decide)]; exact one.up⟩, ?_⟩
  · rw [e 19 (by decide) (by decide) (by decide), e 20 (by decide) (by decide) (by decide), e 21 (by decide) (by decide) (by decide), e 22 (by decide) (by decide) (by decide)]; exact one.at'
  · rw [e 49 (by decide) (by decide) (by decide), e 34 (by decide) (by decide) (by decide), e 54 (by decide) (by decide) (by decide)]; exact sp
/-- `ask2`: also the sectors with the pieces of the long name -/
theorem ask2_one (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N)
    {i t : Nat} {mine : List Nat} {s : Slot} {X : List (Nat × Nat)} (H : Stands D V op i mine s X) {b : Buf} (R : Ready n D V op b) (K : Knows' D V op i t s X b) (h : Change.m x = Change.ask2 x b) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some r) :
    ∃ x', Ends x' n D V op ⟨op.path.getD i [], t, mine, some (s, X.length)⟩ ∧ rounds Change.m D data k x' = some r := by
  unfold Change.ask2 at h; dsimp only at h
  have hh : (if 20 < bget b 49 then 20 else bget b 49 : UInt64).toNat = min 20 (nb b 49) := by
    by_cases q : 20 < nb b 49
    · rw [if_pos (by rw [Fat.lt']; exact q)]; simp only [UInt64.reduceToNat]; omega
    · rw [if_neg (by rw [Fat.lt']; exact q), bget_nb]; simp only [UInt64.reduceToNat]; omega
  generalize (if 20 < bget b 49 then 20 else bget b 49 : UInt64) = h20 at h hh
  obtain ⟨Y, pl⟩ := H.at'
  have p16 : s.at' < 16 := (places_mem.1 (show (s.sector, s.at') ∈ places V mine by rw [pl]; simp)).2
  have i20 : (bget b 20).toNat = s.at' := K.one.at'.2.1
  have i36 : (bget b 20 + 16).toNat = s.at' + 16 := by rw [UInt64.toNat_add, i20]; simp only [UInt64.reduceToNat]; omega
  have u1 : (if bget b 20 < h20 then bget b 53 else 0 : UInt64).toNat = if s.at' < min 20 (nb b 49) then nb b 53 else 0 := by
    by_cases q : s.at' < min 20 (nb b 49)
    · rw [if_pos q, if_pos (by rw [Fat.lt', i20, hh]; exact q)]; rfl
    · rw [if_neg q, if_neg (by rw [Fat.lt', i20, hh]; exact q)]; rfl
  have u2 : (if bget b 20 + 16 < h20 then bget b 54 else 0 : UInt64).toNat = if s.at' + 16 < min 20 (nb b 49) then nb b 54 else 0 := by
    by_cases q : s.at' + 16 < min 20 (nb b 49)
    · rw [if_pos q, if_pos (by rw [Fat.lt', i36, hh]; exact q)]; rfl
    · rw [if_neg q, if_neg (by rw [Fat.lt', i36, hh]; exact q)]; rfl
  generalize (if bget b 20 < h20 then bget b 53 else 0 : UInt64) = v1 at h u1
  generalize (if bget b 20 + 16 < h20 then bget b 54 else 0 : UInt64) = v2 at h u2
  have l53 := R.lows.all 53 (by decide); have l54 := R.lows.all 54 (by decide)
  have R2 : Ready n D V op (bset (bset b 34 v1) 54 v2) := (R.set (by decide) (by rw [u1]; split <;> omega)).set (by decide) (by rw [u2]; split <;> omega)
  have k2 : ∀ j, j ≠ 34 → j ≠ 54 → nb (bset (bset b 34 v1) 54 v2) j = nb b j := fun j h1 h2 => by rw [nb_other _ (by simpa using h2), nb_other _ (by simpa using h1)]
  have bl := R.long
  have rl := run_le (D := D) (op.path.getD i []) X
  refine ask_one B S hx cN H R2 ⟨(k2 16 (by decide) (by decide)).trans K.one.b16, (k2 18 (by decide) (by decide)).trans K.one.b18, by rw [k2 19 (by decide) (by decide), k2 20 (by decide) (by decide), k2 21 (by decide) (by decide), k2 22 (by decide) (by decide)]; exact K.one.at', (k2 49 (by decide) (by decide)).trans K.one.b49, (k2 57 (by decide) (by decide)).trans K.one.up⟩ (fun _ => ?_) h h'
  rw [k2 49 (by decide) (by decide), show nb (bset (bset b 34 v1) 54 v2) 34 = v1.toNat by simp [nbs, set_len, bl], show nb (bset (bset b 34 v1) 54 v2) 54 = v2.toNat by simp [nbs, set_len, bl], u1, u2]
  exact (K.spots _ (by have := K.one.b49; omega)).any
/-- **Between two rounds that look into the directory that shall go** -/
structure Goes (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (i t : Nat) (s : Slot) (X : List (Nat × Nat)) (done list R : List Nat) : Prop where
  ex : ∃ N marks, St x N op.names list marks (tabOf D V) ((list.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D) ∧ N 0 = 6 ∧ Const n D V op N ∧ (∀ j < 64, nb (Change.load x) j = N j)
  small : x.length < 2 ^ 21
  long : (Change.load x).length = 64 + V.top
  few : list.length * V.per ≤ 512
  run : Files.run D V 4096 (cluster s.e) = some (done ++ list ++ R)
  more : More D V (Change.load x) R
  knows : Knows' D V op i t s X (Change.load x)
  open' : nb (Change.load x) 13 = 0
  lives : ((places V done).map (row D)).all live = true
  clean : ∀ r ∈ (places V done).map (row D), ¬ Keeps r
theorem goes_out (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N) {i t : Nat} {s : Slot} {X : List (Nat × Nat)} {done R : List Nat}
    (H : run D V 4096 (cluster s.e) = some (done ++ R)) (R0 : R ≠ []) {b : Buf} (Rb : Ready n D V op b) (b0 : nb b 0 = 6) (b13 : nb b 13 = 0) (K : Knows' D V op i t s X b) (M : More D V b R)
    (a1 : ((places V done).map (row D)).all live = true) (a2 : ∀ r ∈ (places V done).map (row D), ¬ Keeps r)
    (h : Change.m x = Change.more x (Change.tAB x) b) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some r) :
    ∃ x' list' R', Goes x' n D V op i t s X done list' R' ∧ rounds Change.m D data k x' = some r := by
  have Vw := B.view S hx cN; have tp := B.checked.top; have per := B.per; have pos := B.fits.per; have bl := Rb.long; have cb := Rb.nums
  obtain ⟨dp0, dp1⟩ := div_per B
  have g4 : (bget b 4).toNat = V.per := cb.val.2.2.2.1
  have kd : (512 / bget b 4).toNat = 512 / V.per := by rw [UInt64.toNat_div, g4]; rfl
  have okm := run_ok _ _ _ H
  obtain ⟨R1, R2, e, r1, r2, M2, T, _, same⟩ := plan1_says Vw 512 (512 / bget b 4) b R [] (by rw [kd]; exact Nat.div_le_self _ _) M ⟨by simpa using bl, fun j hj => by simp at hj⟩
  unfold Change.more at h; dsimp only at h
  generalize Change.plan1 512 x (Change.tAB x) (512 / bget b 4) b = d at h M2 T same
  rw [List.nil_append] at T; rw [kd] at r1 r2; have R1n := r2 dp0 R0
  have r1' : R1.length * V.per ≤ 512 := Nat.le_trans (Nat.mul_le_mul_right _ r1) dp1
  have r1s : R1.length ≤ 512 := Nat.le_trans r1 (Nat.div_le_self _ _)
  have n3 : ∀ i ∈ fixed, i ≠ 12 ∧ i ≠ 39 ∧ i < 64 := by decide
  have cd : Const n D V op (nb d) := fun i hi => by rw [same i (by have := n3 i hi; omega) (n3 i hi).1 (n3 i hi).2.1]; exact cb i hi
  have dl := T.long
  have ll : (bsize d - 64 - bget d 9).toNat = R1.length := by
    have s : (bsize d).toNat = 64 + V.top + R1.length := by unfold bsize; rw [dl, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have g9 : (bget d 9).toNat = V.top := cd.val.2.2.2.2.2.2.2.2.1
    have s1 : (bsize d - 64).toNat = V.top + R1.length := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s]; simp only [UInt64.reduceToNat]; omega), s]; simp only [UInt64.reduceToNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s1, g9]; omega), s1, g9]; omega
  subst e
  obtain ⟨x', N', marks', S', n0, cN', hx2, q1, q2, q3, r'⟩ := lists_out B S hx cN T R1n r1' (fun c m => okm c (by simp [m])) (d0 := (same 0 (by omega) (by decide) (by decide)).trans b0) (.inr rfl) cd ll h h'
  have at' : ∀ j < 64, j ≠ 12 → j ≠ 15 → j ≠ 39 → nb (Change.load x') j = nb b j := fun j h1 h2 h3 h4 => by rw [q2 j h1, q3 j h1 h3, same j (by omega) h2 h4, Nat.mod_eq_of_lt (Rb.lows.all j h1)]
  refine ⟨x', R1, R2, ⟨⟨N', marks', S', n0, cN', q2⟩, hx2, q1, r1', by rw [List.append_assoc]; exact H, ?_, K.same fun j hj => at' j ?_ ?_ ?_ ?_, by rw [at' 13 (by decide) (by decide) (by decide) (by decide)]; exact b13, a1, a2⟩, r'⟩
  · obtain ⟨e, c1, c2⟩ := M2; refine ⟨e, c1, ?_⟩
    rw [q2 12 (by decide), q3 12 (by decide) (by decide), c2, Nat.mod_eq_of_lt]; split
    · decide
    · obtain ⟨a, R3, rfl⟩ := List.exists_cons_of_ne_nil (l := R2) (by assumption)
      have := c1.2.1.2; omega
  all_goals revert hj; revert j; decide
/-- nothing keeps the directory -/
def Bare (D : Disk) (V : Vol) (s : Slot) : Prop := ∃ old, run D V 4096 (cluster s.e) = some old ∧ ∀ r ∈ ends D V old, ¬ Keeps r
attribute [local irreducible] Change.lefts Change.ask2 Change.more
theorem goes_next (B : Base n D V op) {i t : Nat} {mine : List Nat} {s : Slot} {X : List (Nat × Nat)} (H : Stands D V op i mine s X) {done list R : List Nat} (G : Goes x n D V op i t s X done list R) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some (.ok r)) :
    (∃ x' done' list' R', Goes x' n D V op i t s X done' list' R' ∧ rounds Change.m D data k x' = some (.ok r)) ∨
    (Bare D V s ∧ ∃ x', Ends x' n D V op ⟨op.path.getD i [], t, mine, some (s, X.length)⟩ ∧ rounds Change.m D data k x' = some (.ok r)) := by
  obtain ⟨N, marks, S, N0, cN, Nb⟩ := G.ex
  have hx := G.small; have hx' : x.length < 2 ^ 42 := by omega
  have Vw := B.view S hx cN; have per := B.per; have pos := B.fits.per
  have ll : list.length ≤ 512 := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) G.few
  have r0 : nr x 0 = 6 := (S.nr hx' (i := 0) (by decide)).trans N0
  have okm := run_ok _ _ _ G.run
  have cb : Const n D V op (nb (Change.load x)) := fun j hj => by have : ∀ j ∈ fixed, j < 64 := by decide
                                                                  rw [Nb j (this j hj)]; exact cN j hj
  have Rb : Ready n D V op (Change.load x) := ⟨G.long, cb, ⟨fun j hj => by rw [Nb j hj]; exact S.low j hj⟩⟩
  have L := lefts_says Vw per (S.came B.full hx' (by omega)) (fun c m => okm c (by simp [m])) 512 0 [] list (Change.load x) rfl rfl ll (by rw [G.long]; omega) G.open' (cb 56 (by decide)) (by simp [Files.places]) (by simp [Files.places])
  have m6 : Change.m x = let b := Change.lefts 512 x 0 (512 * Change.g x 4) (Change.load x)
      if bget b 56 == 1 then Change.stop 3 else if bget b 13 == 1 || bget b 12 == 0 then Change.ask2 x b else Change.more x (Change.tAB x) b := by
    unfold Change.m; dsimp only
    rw [if_neg (code_no r0 0 (by decide)), if_neg (code_no r0 1 (by decide)), if_neg (code_no r0 2 (by decide)), if_neg (code_no r0 3 (by decide)), if_neg (code_no r0 4 (by decide)), if_pos (code_yes r0 6 rfl)]
  generalize Change.lefts 512 x 0 (512 * Change.g x 4) (Change.load x) = b at L m6
  dsimp only at m6
  have pd : ∀ Y, (places V (done ++ Y)).map (row D) = (places V done).map (row D) ++ (places V Y).map (row D) := fun Y => by rw [places_append, List.map_append]
  by_cases b56 : nb b 56 = 1
  · rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact b56)] at m6; exact absurd h' (stop_not m6 (by decide))
  rw [if_neg (by rw [beq_iff_eq, u64_nat]; exact b56)] at m6
  rcases L with L | ⟨rfl, L2, L3⟩ | ⟨rfl, L2⟩
  · exact absurd L b56
  · have d2 : ((places V (done ++ list)).map (row D)).all live = true := by rw [pd, List.all_append, G.lives, L2]; rfl
    have d3 : ∀ r ∈ (places V (done ++ list)).map (row D), ¬ Keeps r := fun r m => by
      rw [pd] at m; rcases List.mem_append.1 m with m | m
      · exact G.clean r m
      · exact L3 r m
    obtain ⟨e, c1, c2⟩ := G.more
    by_cases R0 : R = []
    · right; rw [if_pos (by rw [Bool.or_eq_true, beq_iff_eq (a := bget (Change.load x) 12), u64_nat]; exact .inr (by rw [bget_nb]; rw [if_pos R0] at c2; exact c2))] at m6
      refine ⟨⟨_, G.run, fun r m => ?_⟩, ask2_one B S hx cN H Rb G.knows m6 h'⟩
      subst R0; rw [List.append_nil] at m; exact d3 r ((List.takeWhile_prefix _).subset m)
    · left; rw [if_neg (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat, bget_nb, bget_nb]; rw [if_neg R0] at c2; have := G.open'; simp only [UInt64.reduceToNat]; omega)] at m6
      obtain ⟨x', a, b, c, d⟩ := goes_out B S hx cN G.run R0 Rb (by rw [Nb 0 (by decide)]; exact N0) G.open' G.knows G.more d2 d3 m6 h'
      exact ⟨x', _, _, _, c, d⟩
  · right
    have gl := G.long
    rw [if_pos (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat]; exact .inl (by rw [bget_nb]; simp [nbs, gl]))] at m6
    refine ⟨⟨_, G.run, fun r m => ?_⟩, ask2_one B S hx cN H (Rb.set (by decide) (by decide)) (G.knows.same fun j hj => nb_other _ (by rintro rfl; revert hj; decide) _) m6 h'⟩
    unfold ends at m; rw [List.append_assoc, pd, List.takeWhile_append_of_pos (fun q hq => List.all_eq_true.1 G.lives q hq)] at m
    rcases List.mem_append.1 m with m | m
    · exact G.clean r m
    · exact L2 R r m
end Files
