-- SPDX-License-Identifier: GPL-2.0-only
import NanoSeen
/-! # nano = Lean, 26: the rounds along the path -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {op : Op} {data : List UInt8}
/-- the clusters `R` of the directory are not asked for yet -/
def More (D : Disk) (V : Vol) (b : Buf) (R : List Nat) : Prop := ∃ e, Chained D V e R ∧ nb b 12 = if R = [] then 0 else e + 1
theorem run_short (k : Nat) : ∀ {c l}, run D V k c = some l → l.length ≤ k := by
  induction k with
  | zero => intro c l h; cases h
  | succ k ih =>
    intro c l h; unfold Files.run at h; split at h
    · split at h
      · injection h with h; subst h; simp
      · obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.1 h; have := ih h'; simp; omega
    · cases h
theorem plan1_says (Vw : View x n D V) (m : Nat) : ∀ (k : UInt64) (b : Buf) (R todo : List Nat), k.toNat ≤ m → More D V b R → Tail V b todo →
    ∃ R1 R2, R = R1 ++ R2 ∧ R1.length ≤ k.toNat ∧ (k.toNat ≠ 0 → R ≠ [] → R1 ≠ []) ∧ More D V (Change.plan1 m x (Change.tAB x) k b) R2 ∧ Tail V (Change.plan1 m x (Change.tAB x) k b) (todo ++ R1) ∧ (R1 ≠ [] → R1.getLast? = some (nb (Change.plan1 m x (Change.tAB x) k b) 39)) ∧
      ∀ j < 64 + V.top, j ≠ 12 → j ≠ 39 → nb (Change.plan1 m x (Change.tAB x) k b) j = nb b j := by
  have tp := Vw.top
  induction m with
  | zero => intro k b R todo hk M T; exact ⟨[], R, rfl, Nat.zero_le _, fun h => by omega, M, by rw [List.append_nil]; exact T, fun h => absurd rfl h, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro k b R todo hk M T; unfold Change.plan1; dsimp only
    by_cases st : k.toNat = 0 ∨ R = []
    · rw [if_pos (by
        rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat]; rcases st with h | h
        · exact .inl h
        · obtain ⟨e, _, h2⟩ := M; rw [if_pos h] at h2; exact .inr h2)]
      exact ⟨[], R, rfl, Nat.zero_le _, fun h h' => by rcases st with q | q; exact absurd q h; exact absurd q h', M, by rw [List.append_nil]; exact T, fun h => absurd rfl h, fun _ _ _ _ => rfl⟩
    · have k0 : k.toNat ≠ 0 := fun h => st (.inl h)
      obtain ⟨d, R', rfl⟩ := List.exists_cons_of_ne_nil fun h => st (.inr h)
      obtain ⟨e, ⟨rfl, od, C⟩, h12⟩ := M; rw [if_neg (by simp)] at h12
      have o2 := od.2; have T1 := T.long
      rw [if_neg (by rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat, bget_nb]; simp only [UInt64.reduceToNat]; omega)]
      have k1 : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; rfl
      have d1 : (bget b 12 - 1).toNat = d := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, bget_nb]; simp only [UInt64.reduceToNat]; omega)]; rw [bget_nb]; simp only [UInt64.reduceToNat]; omega
      generalize bget b 12 - 1 = c at d1 ⊢
      have nx := Vw.nx (c := c) (by omega); rw [d1] at nx
      have af : Fat.after D V d < 2 ^ 28 := by unfold Fat.after; exact Nat.mod_lt _ (Nat.two_pow_pos 28)
      generalize hv : (if Change.nx x (Change.tAB x) c < 0x0FFFFFF8 then Change.nx x (Change.tAB x) c + 1 else 0 : UInt64) = v12
      have hv' : v12.toNat = if R' = [] then 0 else Fat.after D V d + 1 := by
        rw [← hv]; cases R' with
        | nil => rw [if_neg (by rw [Fat.lt', nx]; have := C; simp only [Chained] at this; simp only [UInt64.reduceToNat]; omega)]; rfl
        | cons a R' => have := C.2.1.2; rw [if_pos (by rw [Fat.lt', nx]; simp only [UInt64.reduceToNat]; omega), UInt64.toNat_add, nx, if_neg (by simp)]; simp only [UInt64.reduceToNat]; omega
      generalize hb : bset (bset b 12 v12) 39 c = b1
      have l1 : b1.length = b.length := by rw [← hb]; simp only [set_len]
      have at1 : ∀ i, nb b1 i = if i = 39 then d else if i = 12 then v12.toNat else nb b i := fun i => by
        rw [← hb, nb_set _ _ _ _ (by simp only [set_len, UInt64.reduceToNat]; omega), nb_set _ _ _ _ (by simp only [UInt64.reduceToNat]; omega), d1]; rfl
      have pu : ∀ i < 64 + V.top, nb (bpush b1 c) i = nb b1 i := fun i hi => by rw [push_nb, if_neg (by omega)]
      have T' := (T.keep (b' := b1) l1 fun i hi => by rw [at1, if_neg (by omega), if_neg (by omega)]).push c
      rw [d1] at T'
      obtain ⟨R1, R2, c1, c2, c3, c4, c5, c6, c7⟩ := ih (k - 1) (bpush b1 c) R' _ (by omega) ⟨_, C, by rw [pu 12 (by omega), at1]; exact hv'⟩ T'
      refine ⟨d :: R1, R2, by rw [c1]; rfl, by rw [List.length_cons]; omega, fun _ _ => by simp, c4, by simpa using c5, fun _ => ?_, fun j hj h1 h2 => by rw [c7 j hj h1 h2, pu j hj, at1, if_neg h2, if_neg h1]⟩
      by_cases r1 : R1 = []
      · subst r1; rw [List.append_nil] at c5
        -- nothing more: 39 stays
        have : ∀ (m : Nat) (k : UInt64) (b : Buf) (R todo : List Nat) , k.toNat ≤ m → More D V b R → Tail V b todo → k.toNat = 0 ∨ R = [] → Change.plan1 m x (Change.tAB x) k b = b := by
          intro m k b R todo _ M _ st; cases m with
          | zero => rfl
          | succ m => unfold Change.plan1; dsimp only; rw [if_pos]
                      rw [Bool.or_eq_true, beq_iff_eq, u64_nat, beq_iff_eq, u64_nat]; rcases st with h | h
                      · exact .inl h
                      · obtain ⟨e, _, h2⟩ := M; rw [if_pos h] at h2; exact .inr h2
        rw [this m (k - 1) (bpush b1 c) R' _ (by omega) ⟨_, C, by rw [pu 12 (by omega), at1]; exact hv'⟩ T' (by
          by_cases q : (k - 1).toNat = 0
          · exact .inl q
          · exact .inr (Classical.byContradiction fun h => c3 q h rfl)), pu 39 (by omega), at1]; rfl
      · rw [← c6 r1]; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil r1; rw [List.getLast?_cons_cons]
theorem clear_says (m : Nat) : ∀ (i e : UInt64) (b : Buf), e.toNat ≤ i.toNat + m → e.toNat ≤ 64 → 64 ≤ b.length → (Change.clear m i e b).length = b.length ∧ ∀ j, nb (Change.clear m i e b) j = if i.toNat ≤ j ∧ j < e.toNat then 0 else nb b j := by
  induction m with
  | zero => intro i e b h _ _; exact ⟨rfl, fun j => by rw [if_neg (by omega)]; rfl⟩
  | succ m ih =>
    intro i e b h he l; unfold Change.clear; by_cases q : i.toNat < e.toNat
    · have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [if_pos (by rw [Fat.lt']; exact q)]; obtain ⟨a, b'⟩ := ih (i + 1) e (bset b i 0) (by omega) he (by rw [set_len]; exact l)
      refine ⟨by rw [a, set_len], fun j => ?_⟩; rw [b', i1, nb_set _ _ _ _ (by omega)]
      by_cases z : j = i.toNat
      · rw [if_neg (by omega), if_pos z, if_pos (by omega)]; rfl
      · rw [if_neg z]; by_cases w : i.toNat ≤ j ∧ j < e.toNat
        · rw [if_pos (by omega), if_pos w]
        · rw [if_neg (by omega), if_neg w]
    · rw [if_neg (by rw [Fat.lt']; exact q)]; exact ⟨rfl, fun j => by rw [if_neg (by omega)]⟩
theorem Scan.same {a c P b b'} (H : Scan D a c P b) (dk : ∀ j ∈ moved, nb b' j = nb b j) : Scan D a c P b' := by
  have hits : ∀ {X}, Hits D a c X b → Hits D a c X b' := fun h => h.keep fun j hj => dk j (by revert hj; revert j; decide)
  have rooms : ∀ {C}, Rooms a C b → Rooms a C b' := fun h => h.keep fun j hj => dk j (by revert hj; revert j; decide)
  rcases H with L | ⟨X, z, Y, e, O⟩
  · exact .inl ⟨L.lives, by rw [dk 32 (by decide), dk 33 (by decide)]; exact L.on, by rw [dk 37 (by decide)]; exact L.count, by rw [dk 38 (by decide)]; exact L.piece, by rw [dk 48 (by decide)]; exact L.runs, hits L.hits, rooms L.rooms⟩
  · exact .inr ⟨X, z, Y, e, O.lives, O.zero, by rw [dk 32 (by decide)]; exact O.on, hits O.hits, rooms O.rooms, by rw [dk 33 (by decide), dk 34 (by decide), dk 35 (by decide), dk 36 (by decide)]; exact O.next⟩
attribute [local irreducible] Change.look Change.plan1 Change.load Change.out Change.okay Change.tAB Change.seen Change.tree Change.dir Change.nums Change.came Change.clear Change.sum Change.chosen
/-- **A round asks for clusters**: what the next one finds. `d` is the buffer in front of the list -/
theorem lists_out (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N)
    {d : Buf} {todo : List Nat} (T : Tail V d todo) (t0 : todo ≠ []) (few : todo.length * V.per ≤ 512) (oks : ∀ c ∈ todo, ok V c) {p : Nat} (d0 : nb d 0 = p) (hp : p = 4 ∨ p = 6) (cd : Const n D V op (nb d)) {l : UInt64} (ll : l.toNat = todo.length)
    (h : Change.m x = Change.out x l (bset d 15 l)) {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) :
    ∃ x' N' marks', St x' N' op.names todo marks' (tabOf D V) ((todo.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D) ∧ N' 0 = p ∧ Const n D V op N' ∧ x'.length < 2 ^ 21 ∧ (Change.load x').length = 64 + V.top ∧ (∀ j < 64, nb (Change.load x') j = N' j) ∧ (∀ j < 64, j ≠ 15 → N' j = nb d j % 2 ^ 32) ∧ Run k x' := by
  have tp := B.checked.top; have per := B.per; have pos := B.fits.per; have dl := T.long
  have td : todo.length ≤ 512 := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) few
  have n3 : ∀ i ∈ fixed, i ≠ 15 ∧ i < 64 := by decide
  have k15 : ∀ i, i ≠ 15 → nb (bset d 15 l) i = nb d i := fun i hi => nb_other _ (by simpa using hi) _
  have v15 : nb (bset d 15 l) 15 = todo.length := (num_set d 15 l (by simp only [UInt64.reduceToNat]; omega)).trans ll
  have c15 : Const n D V op (nb (bset d 15 l)) := fun i hi => by rw [k15 i (n3 i hi).1]; exact cd i hi
  have cv := c15.val; have cN' := cN.val
  have p5 : nb (bset d 15 l) 0 ≠ 5 := by rw [k15 0 (by decide), d0]; omega
  have item : ∀ j < todo.length, nb (bset d 15 l) (64 + V.top + j) = todo.getD j 0 := fun j hj => by rw [k15 _ (by omega)]; exact T.item j hj
  have lw : ∀ a, ok V a → low31 a = a := fun a h => by have := h.2; unfold low31; omega
  have O : Outs V (bset d 15 l) N l.toNat := by
    refine ⟨by rw [set_len, ll]; exact dl, by omega, by rw [k15 0 (by decide), d0]; omega, by rw [cv.2.2.1, cN'.2.2.1], ?_, by rw [v15, ll], cv.2.2.2.2.2.2.2.2.1, by rw [cv.2.2.2.2.2.2.2.2.2.2.1, cN'.2.2.2.2.2.2.2.2.2.2.1], cv.2.2.2.1, cv.2.2.2.2.2.2.2.1, fun h5 => absurd h5 p5, fun _ j hj => ?_, fun h5 => absurd h5 p5⟩
    · rw [cv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, cN'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact ⟨Nat.lt_trans (code_lt op) (by decide), Iff.rfl⟩
    · rw [ll] at hj; rw [item j hj]
      have m : todo.getD j 0 ∈ todo := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
      have g := oks _ m; have en := B.fits.end' _ g; have rn := B.sent.range; have q := g.2
      rw [lw _ g]; exact ⟨by omega, g.1, by omega, by omega⟩
  obtain ⟨S', R⟩ := out_next tp per S hx (by have := names_low B.sent; omega) O h h'
  have lo : listOf V (bset d 15 l) l.toNat = todo := by
    unfold listOf; rw [ll]; apply List.ext_getElem (by simp); intro j a1 a2
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul]; rw [item j a2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a2]
    have := (oks _ (List.getElem_mem a2)).2; exact Nat.mod_eq_of_lt (by simp only [Option.getD_some]; omega)
  have ro : readsOf V (bset d 15 l) l.toNat = todo.flatMap fun a => List.range' (first V (low31 a)) V.per := by unfold readsOf; rw [if_neg p5, lo]
  rw [lo, ro] at S' R
  have mo : (marksOf V (bset d 15 l)).length = V.top := by simp [marksOf]
  have fl : ((todo.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D).length ≤ 512 * 512 := by
    rw [flat_len B.full, spread_len]; exact Nat.mul_le_mul_right 512 few
  have hx2 := S'.short B (by omega) (by omega) (Nat.le_trans fl (by decide))
  have o9 : ofBuf (bset d 15 l) 9 = V.top := by unfold ofBuf; rw [cv.2.2.2.2.2.2.2.2.1]; omega
  have o0 : ofBuf (bset d 15 l) 0 = p := by unfold ofBuf; rw [k15 0 (by decide), d0]; omega
  obtain ⟨q1, q2, _⟩ := load_eq S' (by omega) (by rw [o0]; omega) (by rw [o9]; exact tp)
  exact ⟨_, _, _, S', o0, c15.low B.low, hx2, by rw [q1, o9], q2, fun j _ hj => by unfold ofBuf; rw [k15 j hj], R⟩
/-- the new name of a `rename` -/
def Op.newName : Op → Option Name | .rename _ q => some (q.getLastD []) | _ => none
/-- **Between two rounds on the path**: the directory `t` of name `i`; its clusters `done` were looked through, `list` lies in the input, `R` is still to come -/
structure Paths (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) (op : Op) (i t : Nat) (done list R : List Nat) : Prop where
  ex : ∃ N marks, St x N op.names list marks (tabOf D V) ((list.flatMap fun a => List.range' (first V (low31 a)) V.per).flatMap D) ∧ N 0 = 4 ∧ N 16 = i ∧ Const n D V op N ∧ (∀ j < 64, nb (Change.load x) j = N j)
  small : x.length < 2 ^ 21
  long : (Change.load x).length = 64 + V.top
  name : i < op.path.length
  go : go D V (op.path.take i) V.root = .ok t
  here : ∃ l, Here n D V (op.path.take i) t (done ++ list ++ R) l
  some' : list ≠ [] ∧ list.length * V.per ≤ 512
  prev : Prev (secs V done) (Change.load x)
  scan : Scan D (op.path.getD i []) op.newName (places V done) (Change.load x)
  more : More D V (Change.load x) R
  last : (done ++ list).getLast? = some (nb (Change.load x) 39)
  sum : nb (Change.load x) 42 = (Dir.sumOf (op.path.getD i [])).toNat
  up : nb (Change.load x) 57 = if t = V.root then 0 else t
theorem Prev.same {S b b'} (P : Prev S b) (h : nb b' 50 = nb b 50) (h' : nb b' 51 = nb b 51) : Prev S b' := ⟨by rw [h]; exact P.1, by rw [h']; exact P.2⟩
/-- a round on the path asks for the next clusters of the same directory -/
theorem paths_out (B : Base n D V op) {N : Nat → Nat} {list : List Nat} {marks rest : List UInt8} (S : St x N op.names list marks (tabOf D V) rest) (hx : x.length < 2 ^ 21) (cN : Const n D V op N) {i t : Nat} {done R : List Nat} {l : List Nat}
    (hi : i < op.path.length) (hg : Files.go D V (op.path.take i) V.root = .ok t) (H : Here n D V (op.path.take i) t (done ++ R) l) (R0 : R ≠ []) {b : Buf} (bl : b.length = 64 + V.top) (cb : Const n D V op (nb b)) (b0 : nb b 0 = 4) (b16 : nb b 16 = i)
    (P : Prev (secs V done) b) (Sc : Scan D (op.path.getD i []) op.newName (places V done) b) (M : More D V b R) (b42 : nb b 42 = (Dir.sumOf (op.path.getD i [])).toNat) (b57 : nb b 57 = if t = V.root then 0 else t) (lw : ∀ j ∈ [50, 51] ++ moved, nb b j < 2 ^ 32)
    (h : ∀ d, d = Change.plan1 512 x (Change.tAB x) (512 / bget b 4) b → Change.m x = Change.out x (bsize d - 64 - bget d 9) (bset d 15 (bsize d - 64 - bget d 9))) {Run : Nat → List UInt8 → Prop} [Runs D data Run] {k : Nat} (h' : Run (k + 1) x) :
    ∃ x' list' R', Paths x' n D V op i t done list' R' ∧ Run k x' := by
  have Vw := B.view S hx cN; have tp := B.checked.top; have per := B.per; have pos := B.fits.per
  obtain ⟨dp0, dp1⟩ := div_per B
  have g4 : (bget b 4).toNat = V.per := cb.val.2.2.2.1
  have kd : (512 / bget b 4).toNat = 512 / V.per := by rw [UInt64.toNat_div, g4]; rfl
  have okm := run_ok _ _ _ H.run
  obtain ⟨R1, R2, e, r1, r2, M2, T, r39, same⟩ := plan1_says Vw 512 (512 / bget b 4) b R [] (by rw [kd]; exact Nat.div_le_self _ _) M ⟨by simpa using bl, fun j hj => by simp at hj⟩
  have h := h _ rfl
  generalize Change.plan1 512 x (Change.tAB x) (512 / bget b 4) b = d at h M2 T r39 same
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
  have ok1 : ∀ c ∈ R1, ok V c := fun c m => okm c (by simp [m])
  obtain ⟨x', N', marks', S', n0, cN', hx2, q1, q2, q3, r'⟩ := lists_out B S hx cN T R1n r1' ok1 (d0 := (same 0 (by omega) (by decide) (by decide)).trans b0) (.inl rfl) cd ll h h'
  have nsml := H.top
  have d39 := r39 R1n
  have l39 : nb d 39 < 2 ^ 32 := by have := (ok1 _ (List.mem_of_getLast? d39)).2; omega
  have tok : t < 2 ^ 32 := by have := (run_ok _ _ _ H.run t (by have := (run_chained _ H.run); cases hm : done ++ (R1 ++ R2) with | nil => exact absurd hm this.2 | cons a l => rw [hm] at this; rw [this.1.1]; simp)).2; omega
  have at' : ∀ j < 64, j ≠ 12 → j ≠ 15 → j ≠ 39 → nb b j < 2 ^ 32 → nb (Change.load x') j = nb b j := fun j h1 h2 h3 h4 h5 => by rw [q2 j h1, q3 j h1 h3, same j (by omega) h2 h4, Nat.mod_eq_of_lt h5]
  have i16 := B.sent.few
  refine ⟨x', R1, R2, ⟨⟨N', marks', S', n0, by rw [← q2 16 (by decide), at' 16 (by decide) (by decide) (by decide) (by decide) (by rw [b16]; omega), b16], cN', q2⟩, hx2, q1, hi, hg, ⟨l, by rw [List.append_assoc]; exact H⟩, ⟨R1n, r1'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, r'⟩
  · exact P.same (at' 50 (by decide) (by decide) (by decide) (by decide) (lw 50 (by decide))) (at' 51 (by decide) (by decide) (by decide) (by decide) (lw 51 (by decide)))
  · -- 38 and 39 are not the same: 39 does not move while a directory is looked through
    refine Sc.same fun j hj => at' j ?_ ?_ ?_ ?_ (lw j (List.mem_append_right _ hj)) <;> revert hj <;> revert j <;> decide
  · obtain ⟨e, c1, c2⟩ := M2; refine ⟨e, c1, ?_⟩
    rw [q2 12 (by decide), q3 12 (by decide) (by decide), c2, Nat.mod_eq_of_lt]; split
    · decide
    · obtain ⟨a, R3, rfl⟩ := List.exists_cons_of_ne_nil (l := R2) (by assumption)
      have := c1.2.1.2; omega
  · rw [q2 39 (by decide), q3 39 (by decide) (by decide), Nat.mod_eq_of_lt l39, ← d39]; obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil R1n; rw [List.getLast?_append]; simp [List.getLast?_cons]
  · rw [at' 42 (by decide) (by decide) (by decide) (by decide) (by rw [b42]; have := (Dir.sumOf (op.path.getD i [])).toNat_lt; omega), b42]
  · rw [at' 57 (by decide) (by decide) (by decide) (by decide) (by rw [b57]; split; decide; exact tok), b57]
end Files
