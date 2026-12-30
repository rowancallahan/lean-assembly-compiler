-- SPDX-License-Identifier: GPL-2.0-only
import NanoPath
/-! # nano = Lean, 27: from one directory of the path to the next, and to the last name -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
theorem at_flat {p : Nat} : ∀ {l : List Name} {i : Nat} {r : List UInt8}, (∀ a ∈ l, a.length = 11) → i < l.length → At x p (l.flatten ++ r) → At x (p + 11 * i) (l.getD i []) := by
  intro l; induction l generalizing p with
  | nil => intro i r _ h; simp at h
  | cons a l ih =>
    intro i r h hi A; have al := h a (by simp); rw [List.flatten_cons, List.append_assoc] at A
    cases i with
    | zero => have := A.sub 0 11 (by rw [List.length_append, al]; omega); rw [List.drop_zero, List.take_left' al] at this; exact this
    | succ i =>
      have := A.sub 11 (l.flatten ++ r).length (by rw [List.length_append (as := a), al]; omega); rw [List.drop_left' al, List.take_length] at this
      have := ih (fun a m => h a (by simp [m])) (by simpa using hi) this
      rw [show p + 11 * (i + 1) = p + 11 + 11 * i by omega]; exact this
/-- `Const`, but the number 17 may be 1: the directory gets longer -/
def Const' (n : Nat) (D : Disk) (V : Vol) (op : Op) (f : Nat → Nat) : Prop := Const n D V op fun i => if i = 17 then 0 else f i
theorem Const.but {f : Nat → Nat} (c : Const n D V op f) : Const' n D V op f := fun i hi => by
  show (if i = 17 then 0 else f i) = _; split
  · rename_i h; subst h; exact (c 17 (by decide)).symm.trans c.val.2.2.2.2.2.2.2.2.2.2.2.1 |>.symm.trans rfl
  · exact c i hi
theorem Const'.low {f : Nat → Nat} (c : Const' n D V op f) (l : ∀ i ∈ fixed, second n D V op i < 2 ^ 32) : Const' n D V op fun i => f i % 2 ^ 32 := fun i h => by
  have := c i h; dsimp only at this ⊢; split
  · rename_i q; rw [if_pos q] at this; exact this
  · rename_i q; rw [if_neg q] at this; rw [this, Nat.mod_eq_of_lt (l i h)]
/-- the names that the program compares with -/
theorem names_in' (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks tab rest : List UInt8} (S : St x N op.names list marks tab rest) (hx : x.length < 2 ^ 42) (cN : Const' n D V op N) {i : Nat} (hi : i < op.path.length) {q : UInt64} (hq : q.toNat = 256 + 11 * i) :
    Names x q (op.path.getD i []) op.newName := by
  have A := S.at_names; have nm := B.sent.names
  have ln : (op.path.getD i []).length = 11 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact nm _ (List.getElem_mem hi)
  refine ⟨hx, ln, by rw [hq]; exact at_flat nm hi A, ?_⟩
  have r47 : nr x 47 = op.code := (S.nr hx (i := 47) (by decide)).trans cN.val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases op with
  | rename p q =>
    refine .inr ⟨_, rfl, r47, (B.sent.other p q rfl).2.2, ?_⟩
    rw [(S.places hx).1, show N 3 = (Op.rename p q).path.length from cN.val.2.2.1]
    have l := Fat.flat_len _ nm
    have := A.sub (11 * p.length) (q.getLastD []).length (by unfold Op.names; rw [List.length_append, l]; exact Nat.le_refl _)
    unfold Op.names at this; rw [show 11 * p.length = 11 * (Op.rename p q).path.length from rfl, List.drop_left' l] at this; unfold Op.extra at this; rw [List.take_length] at this; exact this
  | _ => exact .inl ⟨rfl, by rw [r47]; simp [Op.code]⟩
theorem names_in (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks tab rest : List UInt8} (S : St x N op.names list marks tab rest) (hx : x.length < 2 ^ 42) (cN : Const n D V op N) {i : Nat} (hi : i < op.path.length) {q : UInt64} (hq : q.toNat = 256 + 11 * i) :
    Names x q (op.path.getD i []) op.newName := names_in' B S hx cN.but hi hq
theorem Base.view' (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (c : Const' n D V op N) : View x n D V := by
  have hx' : x.length < 2 ^ 42 := by omega
  have g := fun i h => S.nr hx' (i := i) h
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c17, c41, _⟩ := c.val
  refine ⟨B.fits, hx, B.sent.range, B.checked.top, (g 4 (by decide)).trans c4, (g 5 (by decide)).trans c5, (g 6 (by decide)).trans c6, B.checked.copies, (g 7 (by decide)).trans c7, (g 8 (by decide)).trans c8, (g 9 (by decide)).trans c9, (g 11 (by decide)).trans c11, ?_⟩
  have := S.at_table; rw [← (S.places hx').2.2.2.1] at this; exact this
theorem bget_eq {b b' : Buf} {i : UInt64} (h : nb b' i.toNat = nb b i.toNat) : bget b' i = bget b i := UInt64.toNat_inj.1 h
/-- the directory at a path that Lean finds -/
theorem here_of (B : Base n D V op) (hs : sound n D V = true) {d : Path} {t : Nat} (cl : ∀ a ∈ d, a ∉ dots) (h : go D V d V.root = .ok t) : ∃ mine l, Here n D V d t mine l := by
  obtain ⟨k, l, K, s⟩ := sound_kin hs
  have w := go_way d cl h
  obtain ⟨k', l', K', _⟩ := w.mem d K
  cases K' with
  | cons h1 _ _ _ _ => exact ⟨_, l, B.full, B.checked.vol, hs, B.checked.top, ⟨k, K⟩, s, w, h1, cl⟩
/-- **The next directory begins** -/
theorem look_next (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N) {i t : Nat} {mine l : List Nat}
    (hi : i < op.path.length) (hg : go D V (op.path.take i) V.root = .ok t) (H : Here n D V (op.path.take i) t mine l) {b : Buf} (bl : b.length = 64 + V.top) (cb : Const n D V op (nb b)) {i' t' : UInt64} (ei : i'.toNat = i) (et : t'.toNat = t)
    (h : Change.m x = Change.look x (Change.tAB x) i' t' b) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some r) :
    ∃ x' list' R', Paths x' n D V op i t [] list' R' ∧ rounds Change.m D data k x' = some r := by
  have hx' : x.length < 2 ^ 42 := by omega
  have few := B.sent.few
  have g10 : (Change.g x 10).toNat = V.root := (S.nr hx' (i := 10) (by decide)).trans cN.val.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, ne⟩ := run_chained _ H.run
  have tok : ok V t := run_ok _ _ _ H.run t (by cases hm : mine with | nil => exact absurd hm ne | cons a l => rw [hm] at C; rw [C.1]; simp)
  have t2 := tok.2; have tp := H.top
  have q0 : (256 + 11 * i').toNat = 256 + 11 * i := by rw [UInt64.toNat_add, UInt64.toNat_mul, ei]; simp only [UInt64.reduceToNat]; omega
  have Nm := names_in B S hx' cN hi q0
  have su : Change.sum 11 x (256 + 11 * i') 0 = (Dir.sumOf (op.path.getD i [])).toUInt64 := sum_eq hx' 11 (256 + 11 * i') 0 _ Nm.len Nm.here
  unfold Change.look at h; dsimp only at h
  obtain ⟨a1, a2⟩ := clear_says 64 48 56 b (by decide) (by decide) (by omega)
  obtain ⟨b1, b2⟩ := clear_says 64 13 15 _ (by decide) (by decide) (by rw [a1]; omega)
  obtain ⟨c1, c2⟩ := clear_says 64 18 40 _ (by decide) (by decide) (by rw [b1, a1]; omega)
  generalize Change.clear 64 18 40 (Change.clear 64 13 15 (Change.clear 64 48 56 b)) = e at h c1 c2
  have el : e.length = 64 + V.top := by omega
  have ek : ∀ j, nb e j = if (18 ≤ j ∧ j < 40) ∨ (13 ≤ j ∧ j < 15) ∨ (48 ≤ j ∧ j < 56) then 0 else nb b j := fun j => by
    rw [c2, b2, a2]; simp only [UInt64.reduceToNat]
    by_cases q1 : 18 ≤ j ∧ j < 40
    · rw [if_pos q1, if_pos (.inl q1)]
    · rw [if_neg q1]; by_cases q2 : 13 ≤ j ∧ j < 15
      · rw [if_pos q2, if_pos (.inr (.inl q2))]
      · rw [if_neg q2]; by_cases q3 : 48 ≤ j ∧ j < 56
        · rw [if_pos q3, if_pos (.inr (.inr q3))]
        · rw [if_neg q3, if_neg (by omega)]
  have ev : (if (t' == Change.g x 10) = true then 0 else t' : UInt64).toNat = if t = V.root then 0 else t := by
    by_cases q : t = V.root
    · rw [if_pos q, if_pos (by rw [beq_iff_eq, u64_nat, et, g10]; exact q)]; rfl
    · rw [if_neg q, if_neg (by rw [beq_iff_eq, u64_nat, et, g10]; exact q), et]
  generalize (if (t' == Change.g x 10) = true then 0 else t' : UInt64) = v57 at h ev
  rw [su] at h
  have g4 : bget (bset e 57 v57) 4 = bget (bset (bset (bset (bset (bset e 57 v57) 0 4) 16 i') 12 (t' + 1)) 42 (Dir.sumOf (op.path.getD i [])).toUInt64) 4 := (bget_eq (by simp [nbs, set_len, el])).symm
  rw [g4] at h
  generalize hf : bset (bset (bset (bset (bset e 57 v57) 0 4) 16 i') 12 (t' + 1)) 42 (Dir.sumOf (op.path.getD i [])).toUInt64 = f at h
  have fl : f.length = 64 + V.top := by rw [← hf]; simp only [set_len, el]
  have fk : ∀ j, j ∉ [0, 12, 16, 42, 57] → nb f j = nb e j := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [← hf, nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega)]
  have f0 : nb f 0 = 4 := by rw [← hf]; simp [nbs, set_len, el]
  have f16 : nb f 16 = i := by rw [← hf]; simp [nbs, set_len, el, ei]
  have f42 : nb f 42 = (Dir.sumOf (op.path.getD i [])).toNat := by rw [← hf]; simp [nbs, set_len, el]
  have f57 : nb f 57 = if t = V.root then 0 else t := by rw [← ev, ← hf]; simp [nbs, set_len, el]
  have f12 : nb f 12 = t + 1 := by
    have : (t' + 1).toNat = t + 1 := by rw [UInt64.toNat_add, et]; simp only [UInt64.reduceToNat]; omega
    rw [← this, ← hf]; simp [nbs, set_len, el]
  have z : ∀ j ∈ [50, 51] ++ moved, nb f j = 0 := fun j hj => by
    rw [fk j (by revert hj; revert j; decide), ek, if_pos (by revert hj; revert j; decide)]
  have cf : Const n D V op (nb f) := fun j hj => by
    rw [fk j (by revert hj; revert j; decide), ek, if_neg (by revert hj; revert j; decide)]; exact cb j hj
  have z' : ∀ j ∈ moved, nb f j = 0 := fun j hj => z j (List.mem_append_right _ hj)
  refine paths_out B S hx cN hi hg (done := []) (R := mine) H ne fl cf f0 f16 ⟨fun A s e => by simp [secs] at e, fun A r s e => by simp [secs] at e⟩ (.inl ?_) ⟨t, C, by rw [f12, if_neg ne]⟩ f42 f57 (fun j hj => by rw [z j hj]; decide) (fun d hd => by rw [hd]; exact h) h'
  refine ⟨by simp [Files.places], ⟨z' 32 (by decide), z' 33 (by decide)⟩, z' 37 (by decide), z' 38 (by decide), z' 48 (by decide), ⟨z' 18 (by decide), ?_, fun X1 p X2 e => by simp [Files.places] at e⟩, ⟨⟨fun _ => z' 24 (by decide), fun c t e => by simp [Files.places, cands, pairs] at e⟩, ⟨fun _ => z' 28 (by decide), fun c t e => by simp [Files.places, cands, pairs] at e⟩⟩⟩
  rw [z' 55 (by decide)]; cases op.newName <;> rfl
/-- **The directory of name `i` of the path was looked through** -/
structure Got (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (i : Nat) (b : Buf) (t : Nat) (mine : List Nat) : Prop where
  ex : ∃ N list marks rest, St x N op.names list marks (tabOf D V) rest ∧ Const n D V op N
  small : x.length < 2 ^ 21
  long : b.length = 64 + V.top
  nums : Const n D V op (nb b)
  lows : Small b
  name : i < op.path.length
  go : go D V (op.path.take i) V.root = .ok t
  here : ∃ l, Here n D V (op.path.take i) t mine l
  scan : Scan D (op.path.getD i []) op.newName (places V mine) b
  which : nb b 16 = i
  last : nb b 33 ≠ 1 → mine.getLast? = some (nb b 39)
  up : nb b 57 = if t = V.root then 0 else t
  next : Change.m x = Change.chosen x (Change.tAB x) b
/-- a name in the middle of the path: the next directory -/
theorem chosen_next (B : Base n D V op) (fine : op.path.all fineB = true) {i t : Nat} {b : Buf} {mine : List Nat} (G : Got x n D V op i b t mine) (en : i + 1 ≠ op.path.length) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some (.ok r)) :
    ∃ x' t' list' R', Paths x' n D V op (i + 1) t' [] list' R' ∧ rounds Change.m D data k x' = some (.ok r) := by
  obtain ⟨N, list0, marks, rest, S, cN⟩ := G.ex
  have hx := G.small; have hx' : x.length < 2 ^ 42 := by omega
  obtain ⟨l, H⟩ := G.here; have hi := G.name; have A' := G.scan; have b16 := G.which; have m4 := G.next; have few := B.sent.few; have cb := G.nums; have bl := G.long
  have i1 : (bget b 16 + 1).toNat = i + 1 := by rw [UInt64.toNat_add, bget_nb]; simp only [UInt64.reduceToNat]; omega
  have g3 : (Change.g x 3).toNat = op.path.length := (S.nr hx' (i := 3) (by decide)).trans cN.val.2.2.1
  have m5 := m4; unfold Change.chosen at m5; dsimp only at m5
  split at m5
  · exact absurd h' (stop_not m5 (by decide))
  rename_i k1; rw [Fat.lt', bget_nb] at k1
  rw [if_neg (by rw [beq_iff_eq, u64_nat, i1, g3]; exact en)] at m5
  split at m5
  · exact absurd h' (stop_not m5 (by decide))
  rename_i k0; rw [beq_iff_eq, u64_nat, bget_nb] at k0
  split at m5
  · exact absurd h' (stop_not m5 (by decide))
  rename_i k16
  obtain ⟨s, X, Y, o1, o2, o3, _, _, o6, _, o8, _⟩ := A'.one (by simp only [UInt64.reduceToNat] at k1 k0; omega)
  have dr : isDir s.e := by
    intro q; apply k16; rw [beq_iff_eq, u64_nat, UInt64.toNat_and, bget_nb, show UInt64.toNat 23 = 23 from rfl, o8]
    have := congrArg UInt8.toNat q; rw [UInt8.toNat_and] at this; exact this
  have es := all_rows _ _ _ H.run
  have fl : (ends D V (mine)).filter (fun e => decide (Dir.listed e ∧ e.take 11 = op.path.getD i [])) = [s.e] := by rw [← named_those, o1]; rfl
  have ts : op.path.take (i + 1) = op.path.take i ++ [op.path.getD i []] := by rw [List.take_succ, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have gs : ∀ (d : Path) (c : Nat), Files.go D V d c = .ok t → Files.go D V (d ++ [op.path.getD i []]) c = .ok (cluster s.e) := by
    intro d; induction d with
    | nil => intro c h; simp only [Files.go, Except.ok.injEq] at h; subst h; rw [List.nil_append, Files.go, es]; dsimp only; rw [fl]; dsimp only; rw [if_pos dr]; rfl
    | cons a d ih =>
      intro c h; rw [Files.go] at h; rw [List.cons_append, Files.go]; split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i g; rw [if_pos g]; exact ih _ h
          · cases h
        · cases h
  have hg := gs _ _ G.go; rw [← ts] at hg
  have cl : ∀ a ∈ op.path.take (i + 1), a ∉ dots := fun a m => fine_dots (List.all_eq_true.1 fine a (List.mem_of_mem_take m))
  obtain ⟨mine', l', H'⟩ := here_of B H.sound cl hg
  obtain ⟨x', a, b, c, d⟩ := look_next B S hx cN (by omega) hg H' bl cb i1 o6 m5 h'
  exact ⟨x', _, _, _, c, d⟩
theorem path_next (B : Base n D V op) {i t : Nat} {done list R : List Nat} (P : Paths x n D V op i t done list R) {k : Nat} {r} (h' : rounds Change.m D data (k + 1) x = some (.ok r)) :
    (∃ x' i' t' done' list' R', Paths x' n D V op i' t' done' list' R' ∧ rounds Change.m D data k x' = some (.ok r)) ∨ ∃ b mine, Got x n D V op i b t mine := by
  obtain ⟨N, marks, S, N0, N16, cN, Nb⟩ := P.ex
  have hx := P.small; have hx' : x.length < 2 ^ 42 := by omega
  obtain ⟨l, H⟩ := P.here; have hi := P.name
  have Vw := B.view S hx cN; have per := B.per; have pos := B.fits.per; have few := B.sent.few
  have ll : list.length ≤ 512 := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) P.some'.2
  have r0 : nr x 0 = 4 := (S.nr hx' (i := 0) (by decide)).trans N0
  have r16 : (Change.g x 16).toNat = i := (S.nr hx' (i := 16) (by decide)).trans N16
  have q0 : (256 + 11 * Change.g x 16).toNat = 256 + 11 * i := by rw [UInt64.toNat_add, UInt64.toNat_mul, r16]; simp only [UInt64.reduceToNat]; omega
  have Nm := names_in B S hx' cN hi q0
  have okm := run_ok _ _ _ H.run
  have dn : done.length ≤ 4096 := by have := run_short _ H.run; simp only [List.length_append] at this; omega
  have Sm : Small (Change.load x) := ⟨fun j hj => by rw [Nb j hj]; exact S.low j hj⟩
  have p32 : ∀ c, ok V c → first V c + V.per < 2 ^ 32 := fun c h => by have := B.fits.end' c h; have := B.sent.range; omega
  have nd : (secs V (done ++ list)).Nodup := secs_single B.fits (by have := H.mine_single; exact (List.nodup_append.1 this).1) fun c m => okm c (by simp only [List.mem_append] at m ⊢; exact .inl m)
  obtain ⟨A, P', M⟩ := came_scan Vw per p32 Nm (S.came B.full hx' (by omega)) (fun c m => okm c (by simp [m])) dn nd 512 0 [] list _ rfl rfl ll (by rw [P.long]; omega) P.sum (by rw [List.append_nil]; exact P.prev) (by rw [List.append_nil]; exact P.scan)
  have m4 : Change.m x = let b := Change.came 512 x (256 + 11 * Change.g x 16) 0 (512 * Change.g x 4) (Change.load x)
      if bget b 12 == 0 || bget b 33 == 1 then Change.chosen x (Change.tAB x) b else
      let d := Change.plan1 512 x (Change.tAB x) (512 / bget b 4) b
      Change.out x (bsize d - 64 - bget d 9) (bset d 15 (bsize d - 64 - bget d 9)) := by
    unfold Change.m; dsimp only
    rw [if_neg (code_no r0 0 (by decide)), if_neg (code_no r0 1 (by decide)), if_neg (code_no r0 2 (by decide)), if_neg (code_no r0 3 (by decide)), if_pos (code_yes r0 4 rfl)]
  generalize Change.came 512 x (256 + 11 * Change.g x 16) 0 (512 * Change.g x 4) (Change.load x) = b at A P' M m4
  dsimp only at m4
  have fx : ∀ i ∈ fixed, i ∉ [50, 51, 52] ++ moved ∧ i < 64 := by decide
  have cb : Const n D V op (nb b) := fun j hj => by rw [M.2.1 j (fx j hj).1, Nb j (fx j hj).2]; exact cN j hj
  have Sb := M.2.2 Sm
  have bl : b.length = 64 + V.top := M.1.trans P.long
  have Mo : More D V b R := by obtain ⟨e, c1, c2⟩ := P.more; exact ⟨e, c1, by rw [M.2.1 12 (by decide)]; exact c2⟩
  have b57 : nb b 57 = if t = V.root then 0 else t := by rw [M.2.1 57 (by decide)]; exact P.up
  by_cases fin : nb b 12 = 0 ∨ nb b 33 = 1
  · rw [if_pos (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat]; exact fin)] at m4
    -- the whole directory
    have A' : Scan D (op.path.getD i []) op.newName (places V (done ++ list ++ R)) b := by
      rcases fin with h | h
      · obtain ⟨e, _, c2⟩ := Mo; rw [h] at c2; have : R = [] := Classical.byContradiction fun q => by rw [if_neg q] at c2; omega
        subst this; rw [List.append_nil]; exact A
      · rw [places_append]; exact A.more h _
    have h39 : nb b 33 ≠ 1 → (done ++ list ++ R).getLast? = some (nb b 39) := fun q => by
      obtain ⟨e, _, c2⟩ := Mo; rw [fin.resolve_right q] at c2; have : R = [] := Classical.byContradiction fun q => by rw [if_neg q] at c2; omega
      subst this; rw [List.append_nil, M.2.1 39 (by decide)]; exact P.last
    right; exact ⟨b, _, ⟨N, list, marks, _, S, cN⟩, hx, bl, cb, Sb, hi, P.go, ⟨l, H⟩, A', by rw [M.2.1 16 (by decide), Nb 16 (by decide), N16], h39, b57, m4⟩
  · left; rw [if_neg (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat]; exact fin)] at m4
    have R0 : R ≠ [] := fun q => by obtain ⟨e, _, c2⟩ := Mo; rw [if_pos q] at c2; exact fin (.inl c2)
    obtain ⟨x', a, b, c, d⟩ := paths_out B S hx cN hi P.go H R0 bl cb (by rw [M.2.1 0 (by decide), Nb 0 (by decide), N0]) (by rw [M.2.1 16 (by decide), Nb 16 (by decide), N16]) P' A Mo (by rw [M.2.1 42 (by decide)]; exact P.sum) b57
      (fun j hj => Sb.all j (by revert hj; revert j; decide)) (fun d hd => by rw [hd]; exact m4) h'
    exact ⟨x', _, _, _, _, _, c, d⟩
end Files
