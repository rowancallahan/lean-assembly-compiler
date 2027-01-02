/- Nano/Lexer/BldSound3: the building stage against `BldSpec`, third part: the recursive function `t415` is `tr`, one theorem for each mode. -/
import Nano.Lexer.BldSound2
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
open PrjSpec (t164_ok)
variable {t : Buf}

/-- the words `q` and `p` in a mode -/
def Md (t : Buf) (m q p : UInt64) (qw pw : W) : Prop :=
  (m = 0 ∧ q = 2 ∧ p = 0 ∧ qw = O ∧ pw = []) ∨ (m = 6 ∧ Lq t q qw ∧ Lp t q p pw) ∨ ((m = 1 ∨ m = 7 ∨ m = 8 ∨ m = 5) ∧ Lq t q qw ∧ pw = []) ∨ (m = 4 ∧ qw = [] ∧ pw = []) ∨
  ((m = 2 ∨ m = 3) ∧ (q = 0 ∧ qw = [] ∨ q = 1 ∧ qw = [1]) ∧ pw = [])
/-- the modes that may start another one without having read a token -/
def rk (m : UInt64) : Nat := if m = 1 ∨ m = 7 ∨ m = 8 then 0 else 1

/-- what a call of `t415` gives: `r` the end and the output, for the part from `i` on -/
def Res (t : Buf) (cx : Cx) (f : Nat) (m z : UInt64) (qw pw : W) (i : UInt64) (o : Buf) (r : UInt64 × Buf) : Prop :=
  ∃ w, tr cx f m.toNat z qw pw (t.drop i.toNat) = some (w, t.drop r.1.toNat) ∧ r.2 = o ++ w ∧ r.1.toNat ≤ t.length ∧ i.toNat ≤ r.1.toNat ∧ (m ≠ 2 → m ≠ 3 → i.toNat < r.1.toNat) ∧ (m = 2 → z ≠ 0 → r.1.toNat < t.length)

/-- `t415` with `n` steps does what the rules say -/
def Good (t s : Buf) (cx : Cx) (n : Nat) : Prop := ∀ (f : Nat) (m z q p i : UInt64) (o : Buf) (qw pw : W), Md t m q p qw pw → z ≠ 5 → z ≠ 14 → i.toNat ≤ t.length → 2 * (t.length - i.toNat) + rk m < f →
  (t415 n t s m z q p i o).1 ≠ 0 → Res t cx f m z qw pw i o (t415 n t s m z q p i o)

theorem fst0 {o : Buf} : ((0, o) : UInt64 × Buf).1 ≠ 0 → False := fun h => h rfl

/-- `t434`: a `)` behind the part -/
theorem t434_eq (L : t.length < 16777216) (h0 : bget t 0 = 14) {r : UInt64} {o : Buf} (h : (t434 t r o).1 ≠ 0) :
    r ≠ 0 ∧ (t.drop r.toNat).head? = some 7 ∧ r.toNat < t.length ∧ (t434 t r o) = (r + 1, o ++ [7]) ∧ (r + 1).toNat = r.toNat + 1 ∧ (t.drop r.toNat).tail = t.drop (r + 1).toNat := by
  unfold t434 at h ⊢
  by_cases k : bget t r = 7
  case neg => rw [ite_eq_right (bN k)] at h; exact (fst0 h).elim
  have hl := lt_of_hd (by decide) k
  rw [ite_eq_left (bT k)]
  exact ⟨by rintro rfl; rw [h0] at k; exact absurd k (by decide), (head_drop t r 7 (by decide)).2 k, hl, rfl, add1 (by omega), tail_drop L hl⟩

/-- a word `c` at `r`, one that a def's name does not start with -/
theorem at_c (L : t.length < 16777216) (h0 : bget t 0 = 14) {r c : UInt64} (c0 : c ≠ 0) (c14 : c ≠ 14) (h : bget t r = c) :
    r ≠ 0 ∧ (t.drop r.toNat).head? = some c ∧ r.toNat < t.length ∧ (r + 1).toNat = r.toNat + 1 ∧ (t.drop r.toNat).tail = t.drop (r + 1).toNat := by
  have hl := lt_of_hd c0 h
  exact ⟨by rintro rfl; rw [h0] at h; exact absurd h.symm c14, (head_drop t r c c0).2 h, hl, add1 (by omega), tail_drop L hl⟩

theorem mode4 (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} {n : Nat} (G : Good t s cx n) (f : Nat) (z i : UInt64) (o : Buf) (z5 : z ≠ 5) (z14 : z ≠ 14) (q p : UInt64)
    (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) + 1 < f) (h : (t415 (n + 1) t s 4 z q p i o).1 ≠ 0) : Res t cx f 4 z [] [] i o (t415 (n + 1) t s 4 z q p i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp only [t415, show ((4 : UInt64) == 4) = true from rfl, ite_true] at h ⊢
  by_cases i0 : i = 0
  · rw [ite_eq_left (bT i0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN i0)] at h ⊢
  by_cases k18 : bget t i = 18
  case neg => rw [ite_eq_right (bN k18), h0, ite_eq_right (show ¬ ((14 : UInt64) == 19) = true by decide), ite_eq_right (show ¬ ((1 : UInt64) == 0) = true by decide)] at h; exact (fst0 h).elim
  rw [ite_eq_left (bT k18)] at h ⊢
  have T := t140_sound 19 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t i 0 L hi (by simp) (by simp)
  rw [show (0 : UInt64).toNat = 0 from rfl] at T
  generalize t140 16777216 t i 19 0 = c at *
  by_cases k19 : bget t c = 19
  case neg => rw [ite_eq_right (bN k19)] at h; rw [ite_eq_right (by decide)] at h; exact (fst0 h).elim
  obtain ⟨c0, c1, c2, c3, c4⟩ := at_c L h0 (by decide) (by decide) k19
  obtain ⟨T1, T2, T3⟩ := T c0
  rw [ite_eq_left (bT k19)] at h ⊢
  have H := t402_eq L (e := c) T2 16777216 ((t.drop i.toNat).length + 1) i (by omega) (by simp) hi
  by_cases hs : t402 16777216 t i c = 0
  case neg => rw [ite_eq_right (bN hs)] at h; exact (fst0 h).elim
  rw [ite_eq_left (bT hs)] at h ⊢
  rw [hs] at H
  have H' : has (t.length - c.toNat) ((t.drop i.toNat).length + 1) (t.drop i.toNat) = false := H.symm
  have cp := t6_eq 16777216 t i (c + 1) o L (by omega) (by omega) (by omega)
  have sc : slice t i.toNat (c + 1).toNat = slice t i.toNat c.toNat ++ [19] := by
    rw [c3]; unfold slice; rw [show c.toNat + 1 - i.toNat = (c.toNat - i.toNat) + 1 by omega, List.take_add_one, List.getElem?_drop, show i.toNat + (c.toNat - i.toNat) = c.toNat by omega, List.getElem?_eq_getElem c2]
    rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c2] at k19; simpa using k19
  rw [cp, sc] at h ⊢
  have I := G f 0 z 2 0 (c + 1) (o ++ (slice t i.toNat c.toNat ++ [19])) O [] (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) z5 z14 (by omega) (by simp [rk]; omega)
  generalize t415 n t s 0 z 2 0 (c + 1) (o ++ (slice t i.toNat c.toNat ++ [19])) = q1 at *
  obtain ⟨r, o1⟩ := q1
  have pre : ∀ X, tr cx (f + 1) 4 z [] [] (t.drop i.toNat) = X ↔ ((tr cx f 0 z O [] (t.drop (c + 1).toNat)).bind fun (w, r1) => if r1.head? = some 18 then (tr cx f 4 z [] [] r1).map fun (w', r2) => (slice t i.toNat c.toNat ++ [19] ++ w ++ w', r2) else some (slice t i.toNat c.toNat ++ [19] ++ w, r1)) = X := by
    intro X
    simp only [tr]
    rw [ite_eq_right (Classical.not_not.2 ((head_drop t i 18 (by decide)).2 k18)), T3, Option.bind_some, show (t.drop c.toNat).length = t.length - c.toNat from List.length_drop, H', ite_eq_right (by simp [c1]), c4]
  unfold Res
  simp only [show (4 : UInt64).toNat = 4 from rfl]
  dsimp only at h I ⊢
  by_cases e18 : bget t r = 18
  · obtain ⟨r0, r1, r2, -, -⟩ := at_c L h0 (by decide) (by decide) e18
    obtain ⟨w, I1, I2, I3, I4, I5, -⟩ := I r0
    dsimp only at I1 I2 I3 I4 I5
    have I5 := I5 (by decide) (by decide)
    rw [ite_eq_left (bT e18)] at h ⊢
    obtain ⟨w', J1, J2, J3, J4, J5, -⟩ := G f 4 z 0 0 r o1 [] [] (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))) z5 z14 I3 (by simp [rk]; omega) h
    have J5 := J5 (by decide) (by decide)
    refine ⟨slice t i.toNat c.toNat ++ [19] ++ w ++ w', (pre _).2 ?_, by rw [J2, I2]; simp, J3, by omega, fun _ _ => by omega, fun c => absurd c (by decide)⟩
    rw [show (0 : UInt64).toNat = 0 from rfl] at I1
    rw [I1, Option.bind_some]; dsimp only; rw [ite_eq_left r1]
    rw [show (4 : UInt64).toNat = 4 from rfl] at J1; rw [J1]; rfl
  · rw [ite_eq_right (bN e18)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, I5, -⟩ := I h
    dsimp only at I1 I2 I3 I4 I5
    have I5 := I5 (by decide) (by decide)
    refine ⟨slice t i.toNat c.toNat ++ [19] ++ w, (pre _).2 ?_, by rw [I2]; simp, I3, by dsimp only; omega, fun _ _ => by dsimp only; omega, fun c => absurd c (by decide)⟩
    rw [show (0 : UInt64).toNat = 0 from rfl] at I1
    rw [I1, Option.bind_some]; dsimp only; rw [ite_eq_right (fun c => e18 ((head_drop t r 18 (by decide)).1 c))]

/-- the result of a call of `t415`, its parts by name -/
theorem use (h : Res t cx f m z qw pw i o r) {k : Nat} (hk : m.toNat = k) : ∃ w, tr cx f k z qw pw (t.drop i.toNat) = some (w, t.drop r.1.toNat) ∧ r.2 = o ++ w ∧ r.1.toNat ≤ t.length ∧ i.toNat ≤ r.1.toNat ∧ (m ≠ 2 → m ≠ 3 → i.toNat < r.1.toNat) ∧ (m = 2 → z ≠ 0 → r.1.toNat < t.length) := by
  subst hk; exact h

theorem put42 : ([42] : W) = [PUT] := rfl

theorem mode8 (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} {n : Nat} (G : Good t s cx n) (f : Nat) (z q p i : UInt64) (o : Buf) (qw : W) (hq : Lq t q qw)
    (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) < f) (h : (t415 (n + 1) t s 8 z q p i o).1 ≠ 0) : Res t cx f 8 z qw [] i o (t415 (n + 1) t s 8 z q p i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp only [t415, show ((8 : UInt64) == 4) = false from rfl, show ((8 : UInt64) == 8) = true from rfl, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  by_cases i0 : i = 0
  · rw [ite_eq_left (bT i0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN i0)] at h ⊢
  unfold Res
  simp only [show (8 : UInt64).toNat = 8 from rfl, tr]
  have cond : ((if (bget t i == 6) = true then t400 t (t147 t i) else 0) == 99) = true ↔ (bget t i = 6 ∧ t400 t (t147 t i) = 99) := by
    by_cases k6 : bget t i = 6 <;> simp [k6]
  by_cases C0 : bget t i = 6 ∧ t400 t (t147 t i) = 99
  · rw [ite_eq_left (cond.2 C0)] at h ⊢
    have hl := lt_of_hd (by decide) C0.1
    have e1 := add1 (p := i) (by omega)
    have j1 : t147 t i = i + 1 := by
      unfold t147 t0; rw [ite_eq_left ((lt_bsize L).2 hl), C0.1]; rfl
    rw [j1] at C0 h ⊢
    have CP : (nm 99).isPrefixOf (t.drop (i + 1).toNat) = true := by rw [← t400_eq L (by decide), C0.2]; rfl
    have hl7 : i.toNat + 7 ≤ t.length := by
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 CP
      have := congrArg List.length hr; simp [nm] at this; omega
    have e7 : (i + 1 + 6).toNat = i.toNat + 7 := by rw [addU (k := 6) (by omega) (by decide), e1]; rfl
    rw [ite_eq_left ⟨(head_drop t i 6 (by decide)).2 C0.1, by rw [tail_drop L hl]; exact CP⟩, List.drop_drop, ← e7]
    have I := G f 2 7 0 0 (i + 1 + 6) (t26 (t280 118 (t26 o 2)) 9) [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) (by omega) (by simp [rk]; omega)
    generalize t415 n t s 2 7 0 0 (i + 1 + 6) (t26 (t280 118 (t26 o 2)) 9) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases k7 : bget t r = 7
    case neg => rw [ite_eq_right (bN k7)] at h; exact (fst0 h).elim
    obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k7
    obtain ⟨w, I1, I2, I3, I4, -, -⟩ := use (I r0) (k := 2) rfl
    dsimp only at I1 I2 I3 I4
    rw [ite_eq_left (bT k7), I1, Option.bind_some, ite_eq_left r1, r4]
    refine ⟨_, rfl, ?_, by dsimp only; omega, by dsimp only; omega, fun _ _ => by dsimp only; omega, fun c => absurd c (by decide)⟩
    dsimp only
    rw [t408_eq L hq, t409_eq L hq, I2]; simp [bpush, t280_eq, V, nm, LET, PTE]
  · rw [ite_eq_right (fun c => C0 (cond.1 c))] at h ⊢
    have nc : ¬ ((t.drop i.toNat).head? = some 6 ∧ C.isPrefixOf (t.drop i.toNat).tail = true) := by
      rintro ⟨c1, c2⟩
      have c1 := (head_drop t i 6 (by decide)).1 c1
      have hl := lt_of_hd (by decide) c1
      have j1 : t147 t i = i + 1 := by unfold t147 t0; rw [ite_eq_left ((lt_bsize L).2 hl), c1]; rfl
      rw [tail_drop L hl] at c2
      exact C0 ⟨c1, by rw [j1]; exact beq_iff_eq.1 (by rw [t400_eq L (by decide)]; exact c2)⟩
    rw [ite_eq_right nc]
    dsimp only at h ⊢
    obtain ⟨w, S1, S2, S3, S4⟩ := t407_eq L i _ h
    rw [S1]
    refine ⟨_, rfl, ?_, S4, by omega, fun _ _ => S3, fun c => absurd c (by decide)⟩
    dsimp only
    rw [S2, t408_eq L hq, t409_eq L hq]; simp [bpush, PTE]

theorem mode5 (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} {n : Nat} (G : Good t s cx n) (f : Nat) (z q p i : UInt64) (o : Buf) (qw : W) (z5 : z ≠ 5) (z14 : z ≠ 14) (hq : Lq t q qw)
    (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) + 1 < f) (h : (t415 (n + 1) t s 5 z q p i o).1 ≠ 0) : Res t cx f 5 z qw [] i o (t415 (n + 1) t s 5 z q p i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  simp only [t415, show ((5 : UInt64) == 4) = false from rfl, show ((5 : UInt64) == 8) = false from rfl, show ((5 : UInt64) == 5) = true from rfl, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  by_cases i0 : i = 0
  · rw [ite_eq_left (bT i0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN i0)] at h ⊢
  unfold Res
  simp only [show (5 : UInt64).toNat = 5 from rfl, tr]
  have I := G f 8 z q 0 i o qw [] (.inr (.inr (.inl ⟨.inr (.inr (.inl rfl)), hq, rfl⟩))) z5 z14 hi (by simp [rk]; omega)
  generalize t415 n t s 8 z q 0 i o = q1 at *
  obtain ⟨r, o1⟩ := q1
  dsimp only at h I ⊢
  by_cases k31 : bget t r = 31
  · obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k31
    obtain ⟨w, I1, I2, I3, I4, I5, -⟩ := use (I r0) (k := 8) rfl
    dsimp only at I1 I2 I3 I4
    rw [ite_eq_left (bT k31), I1, Option.bind_some, ite_eq_left r1, r4]
    exact ⟨_, rfl, I2, by dsimp only; omega, by dsimp only; omega, fun _ _ => by dsimp only; omega, fun c => absurd c (by decide)⟩
  rw [ite_eq_right (bN k31)] at h ⊢
  by_cases k15 : bget t r = 15
  · obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k15
    obtain ⟨w, I1, I2, I3, I4, I5, -⟩ := use (I r0) (k := 8) rfl
    dsimp only at I1 I2 I3 I4
    rw [ite_eq_left (bT k15)] at h ⊢
    obtain ⟨w', J1, J2, J3, J4, J5, -⟩ := use (G f 5 z q 0 (r + 1) o1 qw [] (.inr (.inr (.inl ⟨.inr (.inr (.inr rfl)), hq, rfl⟩))) z5 z14 (by omega) (by simp [rk]; omega) h) (k := 5) rfl
    rw [I1, Option.bind_some, ite_eq_right (fun c => k31 ((head_drop t r 31 (by decide)).1 c)), ite_eq_left r1, r4, J1]
    exact ⟨_, rfl, by rw [J2, I2]; simp, J3, by omega, fun _ _ => by omega, fun c => absurd c (by decide)⟩
  · rw [ite_eq_right (bN k15)] at h; exact (fst0 h).elim

/-- nothing starts at 0 -/
theorem i_ne : ∀ {n : Nat} {s : Buf} {m z q p i : UInt64} {o : Buf}, (t415 n t s m z q p i o).1 ≠ 0 → i ≠ 0
  | 0, _, _, _, _, _, _, _, h => absurd rfl h
  | n + 1, _, _, _, _, _, _, _, h => by
    rintro rfl; simp only [t415] at h; rw [ite_eq_left (by decide)] at h; exact h rfl

theorem two (m : UInt64) : (m = 2 → (0 : UInt64) ≠ 0 → False) := fun _ h => h rfl

/-- the single step `Q`: modes 1 and 7 -/
theorem modeQ (L : t.length < 16777216) (h0 : bget t 0 = 14) {s : Buf} {cx : Cx} (S : RepS t s cx) {n : Nat} (G : Good t s cx n) (f : Nat) (m z q p i : UInt64) (o : Buf) (qw : W)
    (hm : m = 1 ∨ m = 7) (z5 : z ≠ 5) (z14 : z ≠ 14) (hq : Lq t q qw) (hi : i.toNat ≤ t.length) (hf : 2 * (t.length - i.toNat) < f) (h : (t415 (n + 1) t s m z q p i o).1 ≠ 0) :
    Res t cx f m z qw [] i o (t415 (n + 1) t s m z q p i o) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have i0 := i_ne h
  have m2 : m ≠ 2 := by rcases hm with rfl | rfl <;> decide
  have mm : (if (m == 1) = true then m else if (m == 7) = true then 1 else 0) = 1 := by rcases hm with rfl | rfl <;> rfl
  have M : m.toNat ≠ 4 ∧ m.toNat ≠ 8 ∧ m.toNat ≠ 5 ∧ (m.toNat = 1 ∨ m.toNat = 7) ∧ (m == 4) = false ∧ (m == 8) = false ∧ (m == 5) = false := by rcases hm with rfl | rfl <;> decide
  obtain ⟨M4, M8, M5, M1, c4, c8, c5⟩ := M
  simp only [t415] at h ⊢
  rw [ite_eq_right (bN i0), c4, ite_eq_right Bool.false_ne_true, c8, ite_eq_right Bool.false_ne_true, c5, ite_eq_right Bool.false_ne_true, mm, ite_eq_left (by decide)] at h ⊢
  unfold Res
  rw [tr.eq_5 _ _ _ _ _ _ _ M4 M8 M5, ite_eq_left M1]
  rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
  · rw [ite_eq_left (bT c0)] at h; exact (fst0 h).elim
  rw [ite_eq_right (bN c0)] at h ⊢
  rw [sp, Option.bind_some]
  have cp : ∀ O, t6 16777216 t i (t147 t i) O = O ++ A := fun O => by rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), sA]
  dsimp only
  simp only [a.one 30 (by decide) (by decide), a.one 6 (by decide) (by decide), a.one 32 (by decide) (by decide), show PUT = 42 from rfl, a.one 42 (by decide) (by decide)]
  by_cases k30 : bget t i = 30
  · rw [ite_eq_left (bT k30)] at h ⊢; rw [ite_eq_left k30]
    by_cases k31 : bget t (t147 t i) = 31
    · obtain ⟨r0, r1, r2, r3, r4⟩ := at_c L h0 (by decide) (by decide) k31
      rw [ite_eq_left (bT k31), ite_eq_left r1, r4]
      exact ⟨_, rfl, t408_eq L hq o, by dsimp only; omega, by dsimp only; omega, fun _ _ => by dsimp only; omega, fun c => absurd c m2⟩
    · rw [ite_eq_right (bN k31)] at h ⊢; rw [ite_eq_right (fun c => k31 ((head_drop t _ 31 (by decide)).1 c))]
      obtain ⟨w, E1, E2, E3, E4⟩ := t429_eq L h0 16777216 ((t.drop (t147 t i).toNat).length + 1) (t147 t i) _ (by simp) a2 h
      rw [E1]
      refine ⟨_, rfl, ?_, E4, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
      rw [E2, t408_eq L hq, t431_eq L 16777216 ((t.drop (t147 t i).toNat).length + 1) (t147 t i) 0 _ (by omega) (by simp) a2 (by simp)]
      simp [bpush, PTE]
  rw [ite_eq_right (bN k30)] at h ⊢; rw [ite_eq_right k30]
  by_cases k6 : bget t i = 6
  · rw [ite_eq_left (bT k6)] at h ⊢; rw [ite_eq_left k6]
    have TE : (t400 t (t147 t i) == 114) = T.isPrefixOf (t.drop (t147 t i).toNat) := t400_eq L (by decide)
    by_cases kT : t400 t (t147 t i) = 114
    · rw [ite_eq_left (bT kT)] at h ⊢
      have BP : T.isPrefixOf (t.drop (t147 t i).toNat) = true := by rw [← TE, kT]; rfl
      rw [ite_eq_left BP]
      have K := t164_ok L 16777216 ((t.drop (t147 t i).toNat).length + 1) (t147 t i) 0 a2 (by omega) (by simp) (by simp; omega)
      rw [show (0 : UInt64).toNat = 0 from rfl] at K
      dsimp only at h
      cases hc : PrjSpec.close ((t.drop (t147 t i).toNat).length + 1) (t.drop (t147 t i).toNat) 0 with
      | none => rw [hc] at K; exact absurd K h
      | some r =>
        rw [hc] at K; obtain ⟨K1, K2, K3, rfl⟩ := K
        generalize t164 16777216 t (t147 t i) 0 = c at *
        have K4 : (t147 t i).toNat + 6 < c.toNat := close_nm L a2 BP hc K3
        have s1 : (c - 1).toNat = c.toNat - 1 := subU (by simp; omega)
        have s6 : (t147 t i + 6).toNat = (t147 t i).toNat + 6 := addU (k := 6) (by omega) (by decide)
        refine ⟨_, rfl, ?_, K3, by dsimp only; omega, fun _ _ => by dsimp only; omega, fun c => absurd c m2⟩
        dsimp only
        rw [ite_eq_right (bN K1), t408_eq L hq, t6_eq _ t _ _ _ L (by omega) (by omega) (by omega), s1, s6, List.length_drop, sl_drop (by omega) K3, t280_nm]
        simp [bpush, CAI]
    · rw [ite_eq_right (bN kT)] at h ⊢
      rw [ite_eq_right (by rw [← TE]; exact bN kT)]
      have I := G f 1 7 q 0 (t147 t i) (t26 o 6) qw [] (.inr (.inr (.inl ⟨.inl rfl, hq, rfl⟩))) (by decide) (by decide) a2 (by simp [rk]; omega)
      generalize t415 n t s 1 7 q 0 (t147 t i) (t26 o 6) = q1 at *
      obtain ⟨r, o1⟩ := q1
      dsimp only at h I ⊢
      obtain ⟨r0, r1, r2, r3, r4, r5⟩ := t434_eq L h0 h
      obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I r0) (k := 1) rfl
      dsimp only at I1 I2 I3 I4
      rw [r3, I1, Option.bind_some]
      dsimp only
      rw [ite_eq_left r1, r5]
      exact ⟨_, rfl, by rw [I2]; simp [bpush], by omega, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (bN k6)] at h ⊢; rw [ite_eq_right k6]
  by_cases k32 : bget t i = 32
  · rw [ite_eq_left (bT k32)] at h ⊢; rw [ite_eq_left k32]
    have I := G f 2 33 0 0 (t147 t i) (t26 o 32) [] [] (.inr (.inr (.inr (.inr ⟨.inl rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega)
    generalize t415 n t s 2 33 0 0 (t147 t i) (t26 o 32) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    by_cases r0 : r = 0
    · rw [ite_eq_left (bT r0)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN r0)] at h ⊢
    obtain ⟨w, I1, I2, I3, I4, -, I6⟩ := use (I r0) (k := 2) rfl
    have I6 := I6 rfl (by decide)
    dsimp only at I1 I2 I3 I4 I6
    have r3 := add1 (p := r) (by omega)
    rw [I1, Option.bind_some]
    dsimp only
    rw [tail_drop L I6]
    have J := G f 1 34 q 0 (r + 1) (t26 o1 33) qw [] (.inr (.inr (.inl ⟨.inl rfl, hq, rfl⟩))) (by decide) (by decide) (by omega) (by simp [rk]; omega)
    generalize t415 n t s 1 34 q 0 (r + 1) (t26 o1 33) = q2 at *
    obtain ⟨e, o2⟩ := q2
    dsimp only at h J ⊢
    by_cases k34 : bget t e = 34
    case neg => rw [ite_eq_right (bN k34)] at h; exact (fst0 h).elim
    obtain ⟨e0, e1, e2, e3, e4⟩ := at_c L h0 (by decide) (by decide) k34
    rw [ite_eq_left (bT k34)] at h ⊢
    obtain ⟨w1, J1, J2, J3, J4, -⟩ := use (J e0) (k := 1) rfl
    dsimp only at J1 J2 J3 J4
    rw [J1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun c => c e1), e4]
    have K := G f 1 z q 0 (e + 1) (t26 o2 34) qw [] (.inr (.inr (.inl ⟨.inl rfl, hq, rfl⟩))) z5 z14 (by omega) (by simp [rk]; omega)
    generalize t415 n t s 1 z q 0 (e + 1) (t26 o2 34) = q3 at *
    obtain ⟨c, o3⟩ := q3
    dsimp only at h K ⊢
    by_cases k87 : bget t c = 87
    · rw [ite_eq_left (bT k87)] at h; exact absurd rfl h
    rw [ite_eq_right (bN k87)] at h ⊢
    obtain ⟨w2, K1, K2, K3, K4, -⟩ := use (K h) (k := 1) rfl
    dsimp only at K1 K2 K3 K4
    rw [K1, Option.bind_some]
    dsimp only
    rw [ite_eq_right (fun x => k87 ((head_drop t c 87 (by decide)).1 x))]
    exact ⟨_, rfl, by rw [K2, J2, I2]; simp [bpush], K3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (bN k32)] at h ⊢; rw [ite_eq_right k32]
  by_cases k42 : bget t i = 42
  · rw [ite_eq_left (bT k42)] at h ⊢; rw [ite_eq_left k42]
    have I := G f 7 0 q 0 (t147 t i) (t26 o 42) qw [] (.inr (.inr (.inl ⟨.inr (.inl rfl), hq, rfl⟩))) (by decide) (by decide) a2 (by simp [rk]; omega)
    generalize t415 n t s 7 0 q 0 (t147 t i) (t26 o 42) = q1 at *
    obtain ⟨r, o1⟩ := q1
    dsimp only at h I ⊢
    obtain ⟨w, I1, I2, I3, I4, -⟩ := use (I (i_ne h)) (k := 7) rfl
    dsimp only at I1 I2 I3 I4
    obtain ⟨w', J1, J2, J3, J4, -⟩ := use (G f 3 0 0 0 r o1 [] [] (.inr (.inr (.inr (.inr ⟨.inr rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) I3 (by simp [rk]; omega) h) (k := 3) rfl
    rw [I1, Option.bind_some]
    dsimp only
    rw [J1]
    exact ⟨_, rfl, by rw [J2, I2]; simp [bpush], J3, by omega, fun _ _ => by omega, fun c => absurd c m2⟩
  rw [ite_eq_right (bN k42)] at h ⊢; rw [ite_eq_right k42]
  by_cases k14 : bget t i = 14
  case neg => rw [ite_eq_right (bN k14)] at h; exact (fst0 h).elim
  rw [ite_eq_left (bT k14)] at h ⊢; rw [ite_eq_left (by rw [a.hd, k14])]
  have tA := at_tk a
  have D := in_ds L S a1 a2 tA sA
  have AR := t432_eq L (t147 t i)
  -- the plain name
  have plain : ∃ w, some ([6] ++ (if A = cx.inp then API else APP) ++ A ++ qw ++ [7], t.drop (t147 t i).toNat) = some (w, t.drop (t147 t i).toNat) ∧
      t26 (t408 t q (t6 16777216 t i (t147 t i) (t280 (if (t150 t i (t147 t i) (bget s 1) (bget s 2) == 1) = true then 106 else 97) (t26 o 6)))) 7 = o ++ w ∧
      (t147 t i).toNat ≤ t.length ∧ i.toNat ≤ (t147 t i).toNat ∧ (m ≠ 2 → m ≠ 3 → i.toNat < (t147 t i).toNat) ∧ (m = 2 → z ≠ 0 → (t147 t i).toNat < t.length) := by
    refine ⟨_, rfl, ?_, a2, by omega, fun _ _ => a1, fun c => absurd c m2⟩
    rw [t408_eq L hq, cp, t280_nm]
    by_cases x : A = cx.inp
    · rw [ite_eq_left (bT ((is_inp L S a1 a2 tA sA).2 x)), ite_eq_left x]; simp [bpush, API]
    · rw [ite_eq_right (bN (fun c => x ((is_inp L S a1 a2 tA sA).1 c))), ite_eq_right x]; simp [bpush, APP]
  rcases hm with rfl | rfl
  case inr =>
    rw [ite_eq_right (show ¬ ((7 : UInt64).toNat = 1 ∧ cx.ds.contains A = true) from fun c => absurd c.1 (by decide)), ite_eq_right (show ¬ ((7 : UInt64).toNat = 1 ∧ argS (t.drop (t147 t i).toNat) = true) from fun c => absurd c.1 (by decide))]
    exact plain
  simp only [show ((1 : UInt64) == 7) = false from rfl, Bool.false_eq_true, ite_false, show (1 : UInt64).toNat = 1 from rfl, true_and] at h ⊢
  by_cases inD : t414 16777216 s 3 t i (t147 t i) = 1
  · rw [inD] at D
    rw [ite_eq_left (show cx.ds.contains A = true from D.symm)]
    simp only [inD, show ((1 : UInt64) == 1) = true from rfl, show ((1 : UInt64) == 0) = false from rfl, show ((1 : UInt64) == 2) = false from rfl, ite_true, Bool.false_eq_true, ite_false] at h ⊢
    have SF := is_self L S a1 a2 tA sA
    by_cases sf : (if (q == 2) = true then 0 else t413 16777216 s (bget s 0) t i (t147 t i)) = 1
    · rw [ite_eq_left (bT sf)] at h; exact (fst0 h).elim
    rw [ite_eq_right (bN sf)] at h ⊢
    rw [ite_eq_right (show ¬ (A = cx.self ∧ qw ≠ O) by
      rintro ⟨e1, e2⟩
      by_cases q2 : q = 2
      · subst q2; rcases hq with ⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact e2 e
        all_goals exact absurd e (by decide)
      · rw [ite_eq_right (bN q2)] at sf
        exact sf (beq_iff_eq.1 (SF.trans (beq_iff_eq.2 e1))))]
    obtain ⟨w', J1, J2, J3, J4, -⟩ := use (G f 3 0 0 0 (t147 t i) (t6 16777216 t i (t147 t i) o) [] [] (.inr (.inr (.inr (.inr ⟨.inr rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega) h) (k := 3) rfl
    rw [J1]
    refine ⟨_, rfl, ?_, J3, Nat.le_trans (Nat.le_of_lt a1) J4, fun _ _ => Nat.lt_of_lt_of_le a1 J4, fun c => absurd c m2⟩
    show t408 t q (t415 n t s 3 0 0 0 (t147 t i) (t6 16777216 t i (t147 t i) o)).2 = _
    rw [t408_eq L hq, J2, cp]; simp
  rw [bF inD] at D
  rw [ite_eq_right (show ¬ cx.ds.contains A = true by rw [← D]; decide)]
  by_cases ar : t432 t (t147 t i) = 1
  · rw [ar] at AR
    rw [ite_eq_left (show argS (t.drop (t147 t i).toNat) = true from AR.symm)]
    simp only [bF inD, ar, show ((1 : UInt64) == 1) = true from rfl, show ((2 : UInt64) == 0) = false from rfl, show ((2 : UInt64) == 2) = true from rfl, ite_true, Bool.false_eq_true, ite_false] at h ⊢
    simp only [cp, t280_nm] at h ⊢
    obtain ⟨w', J1, J2, J3, J4, -⟩ := use (G f 3 0 0 0 (t147 t i) _ [] [] (.inr (.inr (.inr (.inr ⟨.inr rfl, .inl ⟨rfl, rfl⟩, rfl⟩)))) (by decide) (by decide) a2 (by simp [rk]; omega) h) (k := 3) rfl
    rw [J1]
    exact ⟨_, rfl, by simp only [J2, t408_eq L hq]; simp [bpush, APP], J3, Nat.le_trans (Nat.le_of_lt a1) J4, fun _ _ => Nat.lt_of_lt_of_le a1 J4, fun c => absurd c m2⟩
  · rw [ite_eq_right (show ¬ argS (t.drop (t147 t i).toNat) = true by rw [← AR]; exact bN ar)]
    simp only [bF inD, bF ar, show ((0 : UInt64) == 0) = true from rfl, ite_true, Bool.false_eq_true, ite_false] at h ⊢
    exact plain

end BldSpec
