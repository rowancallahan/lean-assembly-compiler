/- Nano/Lexer/BldSound8: the building stage against `BldSpec`, eighth part: the loop over the defs, whether anything is built, and the helper defs in front. -/
import Nano.Lexer.BldSound7
import Nano.Lexer.LstTop
namespace BldSpec
open C DsSpec FunSpec CtrSpec LstSpec
variable {t : Buf}

theorem path_fst (L : t.length < 16777216) {i e : UInt64} (h : i.toNat < t.length) (k : bget t i ≠ 1) (h0 : t140 16777216 t i 1 0 = e) (e0 : e ≠ 0) : i.toNat < e.toNat := by
  subst h0
  obtain ⟨e1, e2, e3⟩ := t140_sound 1 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t i 0 L (Nat.le_of_lt h) (by simp) (by simp) e0
  have := upto_pos (x := bget t i) e3 (by rw [head_bget t i h]; rfl) k k
  rw [slice_len e1 e2] at this; omega

/-- **`t424` is `go`** -/
theorem t424_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (s : Buf) (ds : Defs) (o : Buf), i.toNat ≤ t.length → t.length - i.toNat < f → Tab s ds → (s.length ≤ i.toNat ∨ s.length = 3) → t424 n t i s o ≠ [] →
    ∃ w, go f ds (t.drop i.toNat) = some w ∧ t424 n t i s o = o ++ w
  | 0, _, _, _, _, _, _, _, _, _, h => absurd rfl h
  | _ + 1, 0, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, f + 1, i, s, ds, o, hi, hf, hT, hs, h => by
    simp only [t424] at h ⊢
    unfold go
    by_cases hl : i < bsize t
    case neg =>
      have l := (not_congr (lt_bsize L)).1 hl
      rw [ite_eq_right hl, List.drop_eq_nil_of_le (by omega), ite_eq_left rfl]
      exact ⟨[], rfl, by simp⟩
    have l := (lt_bsize L).1 hl
    rw [ite_eq_left hl] at h ⊢
    rw [ite_eq_right (show ¬ t.drop i.toNat = [] by rw [head_bget t i l]; simp)]
    by_cases k : bget t i = 1
    · have ei := add1 (p := i) (by omega)
      rw [ite_eq_left (bT k)] at h ⊢
      rw [ite_eq_left ((head_drop t i 1 (by decide)).2 k), tail_drop L l]
      have rz : ∀ q : UInt64, q = 0 → (if (q == 0) = true then (if (i == 0) = true then (if (bget t i == 1) = true then 0 else t140 16777216 t i 1 0) else 0) else t140 16777216 t q 1 0) = 0 := by
        rintro _ rfl; rw [ite_eq_left (by decide), ite_eq_left (bT k)]; split <;> rfl
      by_cases k14 : bget t (i + 1) = 14
      case neg => rw [ite_eq_right (bN k14), rz 0 rfl] at h; exact absurd rfl h
      rw [ite_eq_left (bT k14)] at h ⊢
      rcases tok_at L (i + 1) with ⟨c0, sn⟩ | ⟨r0, -, a1, a2, A, a, sp, sA⟩
      · rw [rz _ c0] at h; exact absurd rfl h
      rw [sp, Option.bind_some]
      dsimp only
      rw [ite_eq_right (by rw [a.hd, k14]; simp)]
      rw [ite_eq_right (bN r0)] at h ⊢
      have r2 : (i + 1).toNat + 2 ≤ (t147 t (i + 1)).toNat := by
        have := name_two sp (by rw [a.hd, k14]); rw [← sA, slice_len (by omega) a2] at this; omega
      generalize t147 t (i + 1) = r at *
      by_cases e0 : t140 16777216 t r 1 0 = 0
      · rw [ite_eq_left (bT e0)] at h; exact absurd rfl h
      obtain ⟨e1, e2, e3⟩ := t140_sound 1 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t r 0 L a2 (by simp; omega) (by simp) e0
      rw [show (0 : UInt64).toNat = 0 from rfl] at e3
      rw [ite_eq_right (bN e0), ite_eq_left (bT k)] at h ⊢
      rw [e3, Option.bind_some]
      dsimp only
      generalize t140 16777216 t r 1 0 = e at *
      -- the def alone
      have D : t6 16777216 t (i + 1) e bnew = slice t (i + 1).toNat e.toNat := by rw [t6_eq _ t _ _ _ L e2 (by omega) (by omega)]; rfl
      have P : t6 16777216 t i r o = o ++ ([1] ++ A) := by
        rw [t6_eq _ t _ _ _ L a2 (by omega) (by omega), slice_cons (i := i.toNat) (by omega) a2, ← BufL.bget_eq_getD, k, ← ei, sA]; rfl
      rw [D, P] at h ⊢
      have r' : (r - (i + 1)).toNat = r.toNat - (i + 1).toNat := subU (by omega)
      have ld : (slice t (i + 1).toNat e.toNat).length = e.toNat - (i + 1).toNat := slice_len (by omega) e2
      have hd0 : bget (slice t (i + 1).toNat e.toNat) 0 = 14 := by
        have x : t.getD (i + 1).toNat 0 = 14 := k14
        rw [slice_cons (i := (i + 1).toNat) (by omega) e2, x]; rfl
      have hnm : slice (slice t (i + 1).toNat e.toNat) 0 (r - (i + 1)).toNat = A := by
        rw [r', ← sA]; unfold slice; rw [List.drop_zero, List.take_take, Nat.sub_zero]; congr 1; omega
      have hdr : (slice t (i + 1).toNat e.toNat).drop (r - (i + 1)).toNat = slice t r.toNat e.toNat := by
        rw [slice_drop, r']; congr 1; omega
      generalize hR : t422 (slice t (i + 1).toNat e.toNat) (r - (i + 1)) s (o ++ ([1] ++ A)) = R at h ⊢
      by_cases R0 : R.1 = 0
      · rw [ite_eq_left (bT R0)] at h; exact absurd rfl h
      rw [ite_eq_right (bN R0)] at h ⊢
      obtain ⟨w, b, F1, F2, F3, F4, F5, F6⟩ := t422_eq (t := slice t (i + 1).toNat e.toNat) (r := r - (i + 1)) (n := A) (s0 := s) (ds := ds) (by omega) hd0 hT (by omega) (by omega) hnm (at_tk a) (by rw [a.hd, k14]) (by omega) (o ++ ([1] ++ A)) (by rw [hR]; exact R0)
      rw [hR] at F2 F3 F4 F5
      rw [hdr] at F1
      rw [F1, Option.bind_some]
      dsimp only
      rw [F2] at h ⊢
      have sN : R.2.1.length ≤ e.toNat ∨ R.2.1.length = 3 := by
        cases b with
        | false => rw [F5 rfl]; rcases hs with q | q; exact .inl (by omega); exact .inr q
        | true => have := F6 rfl; left; rcases hs with q | q <;> omega
      obtain ⟨w', J1, J2⟩ := t424_eq L n f e R.2.1 _ _ e2 (by omega) F3 sN h
      rw [J1]
      exact ⟨_, rfl, by rw [J2]; simp⟩
    · rw [ite_eq_right (bN k)] at h ⊢
      rw [ite_eq_right (fun c => k ((head_drop t i 1 (by decide)).1 c))]
      have E : (if (i == 0) = true then (if (i == 0) = true then (if (bget t i == 1) = true then 0 else t140 16777216 t i 1 0) else 0) else t140 16777216 t i 1 0) = t140 16777216 t i 1 0 := by rw [ite_eq_right (bN k)]; split <;> rfl
      rw [E] at h ⊢
      by_cases e0 : t140 16777216 t i 1 0 = 0
      · rw [ite_eq_left (bT e0)] at h; exact absurd rfl h
      have e4 := path_fst L l k rfl e0
      obtain ⟨e1, e2, e3⟩ := t140_sound 1 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t i 0 L hi (by simp) (by simp) e0
      rw [show (0 : UInt64).toNat = 0 from rfl] at e3
      rw [ite_eq_right (bN e0), ite_eq_right (bN k)] at h ⊢
      rw [e3, Option.bind_some]
      dsimp only
      generalize t140 16777216 t i 1 0 = e at *
      rw [t6_eq _ t _ _ _ L e2 e1 (by omega)] at h ⊢
      obtain ⟨w', J1, J2⟩ := t424_eq L n f e s ds _ e2 (by omega) hT (by rcases hs with q | q; exact .inl (by omega); exact .inr q) h
      rw [J1]
      exact ⟨_, rfl, by rw [J2]; simp⟩

/-- `t140` gives 0 only where `upto` fails -/
theorem t140_zero (L : t.length < 16777216) {c : UInt64} (c5 : c ≠ 5) (c14 : c ≠ 14) : ∀ (n f : Nat) (i d : UInt64), (i ≠ 0 ∨ (i.toNat < t.length ∧ bget t i ≠ 1 ∧ bget t i ≠ c)) → i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f → d.toNat ≤ i.toNat →
    t140 n t i c d = 0 → upto c f (t.drop i.toNat) d.toNat = none
  | 0, _, _, _, _, _, h, _, _, _ => by omega
  | _, 0, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, d, h0, h1, h2, h3, h4, h => by
    simp only [t140] at h
    by_cases hl : i < bsize t
    case neg =>
      rw [ite_eq_right hl] at h; have := (not_congr (lt_bsize L)).1 hl
      rcases h0 with q | q; exact absurd h q; omega
    have l := (lt_bsize L).1 hl
    rw [ite_eq_left hl] at h
    have U : ∀ X, splitTok (t.drop i.toNat) = X → upto c (f + 1) (t.drop i.toNat) d.toNat = X.bind fun (a, r) =>
        if a = [1] ∨ (a = [c] ∧ d.toNat = 0) then some ([], t.drop i.toNat) else (upto c f r (if a = [6] then d.toNat + 1 else if a = [7] then d.toNat - 1 else d.toNat)).map fun (w, r') => (a ++ w, r') := by
      rintro _ rfl; rw [head_bget t i l]; simp only [upto]
    by_cases g0 : t0 t i = 0
    · rw [U _ (DsSpec.t0_none t i L l g0)]; rfl
    rw [ite_eq_right (bN g0)] at h
    have a := at_tok t i L l g0
    have a1 := a.lt; have a2 := a.le
    rw [U _ a.sp, Option.bind_some]
    dsimp only
    simp only [a.one 1 (by decide) (by decide), a.one c c5 c14, a.one 6 (by decide) (by decide), a.one 7 (by decide) (by decide)]
    by_cases k1 : bget t i = 1
    · rw [ite_eq_left (bT k1)] at h; rcases h0 with q | q; exact absurd h q; exact absurd k1 q.2.1
    rw [ite_eq_right (bN k1)] at h
    by_cases kc : bget t i = c ∧ d = 0
    · rw [ite_eq_left (by rw [ite_eq_left (bT kc.1), kc.2]; rfl)] at h; rcases h0 with q | q; exact absurd h q; exact absurd kc.1 q.2.2
    rw [ite_eq_right (show ¬ ((if (bget t i == c) = true then d else 1) == 0) = true by
      by_cases k : bget t i = c
      · rw [ite_eq_left (bT k)]; exact bN fun e => kc ⟨k, e⟩
      · rw [ite_eq_right (bN k)]; decide)] at h
    rw [ite_eq_right (by rintro (x | ⟨x, y⟩); exact k1 x; exact kc ⟨x, UInt64.toNat_inj.1 y⟩)]
    have I := t140_zero L c5 c14 n f (t0 t i) _ (.inl g0) a2 (by omega) (by omega) (by rw [dep (by omega)]; repeat' split
                                                                                       all_goals omega) h
    rw [dep (by omega)] at I; rw [I]; rfl

/-- `[x, y)` in `t` and the state `w` of `bare1` -/
def Sb (t : Buf) (x y : UInt64) (w : W) : Prop := (y = 0 ∧ w = []) ∨ (x = 1 ∧ y = 1 ∧ w = [4]) ∨ (x.toNat < y.toNat ∧ y.toNat ≤ t.length ∧ w = slice t x.toNat y.toNat)
theorem getD_drop (t : Buf) (j k : UInt64) (h : (j + k).toNat = j.toNat + k.toNat) : (t.drop j.toNat).getD k.toNat 0 = bget t (j + k) := by
  rw [BufL.bget_eq_getD, h]; simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **`t423` is `bare1`** -/
theorem bare1_eq (L : t.length < 16777216) : ∀ (n f : Nat) (x y p i : UInt64) (w : W), Sb t x y w → t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length →
    (t423 n t x y p i == 1) = bare1 f w p (t.drop i.toNat)
  | 0, _, _, _, _, _, _, _, h, _, _ => by omega
  | _, 0, _, _, _, _, _, _, _, h, _ => by omega
  | n + 1, f + 1, x, y, p, i, w, hw, h1, h2, h3 => by
    simp only [t423, bare1]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, tj, a1, a2, A, a, sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; rfl
    rw [ite_eq_right (bN c0), sp]
    dsimp only
    have ei := add1 (p := i) (by omega)
    have lA : A.length = (t147 t i).toNat - i.toNat := by rw [← sA, slice_len (Nat.le_of_lt a1) a2]
    have hD : A.headD 0 = bget t i := by have := a.hd; cases A with | nil => cases this | cons x l => simpa using this
    have IH := fun x y p w hw => bare1_eq L n f x y p (t147 t i) w hw (by omega) (by omega) a2
    rw [a.hd]
    by_cases q : bget t i = 14
    case neg =>
      rw [ite_eq_right (bN q), ite_eq_right (show ¬ some (bget t i) = some 14 by simpa using q)]
      by_cases q1 : bget t i = 1
      · rw [ite_eq_left (bT q1), ite_eq_left ((a.one 1 (by decide) (by decide)).2 q1)]; exact IH _ _ _ _ (.inl ⟨rfl, rfl⟩)
      rw [ite_eq_right (bN q1), ite_eq_right (fun e => q1 ((a.one 1 (by decide) (by decide)).1 e)), IH _ _ _ _ hw]
      congr 1
      rw [hD]
      by_cases c : t147 t i = i + 1
      · rw [ite_eq_left (bT c), ite_eq_left (by rw [lA, c]; omega)]
      · rw [ite_eq_right (bN c), ite_eq_right (fun h => c (UInt64.toNat_inj.1 (by omega)))]
    rw [ite_eq_left (bT q), ite_eq_left (show some (bget t i) = some 14 by rw [q])]
    generalize hj : t147 t i = j at *
    have K0 : (t.drop j.toNat).headD 0 = bget t j := by have := getD_drop t j 0 (by simp); rw [show j + 0 = j by simp] at this; rw [← this]; cases t.drop j.toNat <;> rfl
    by_cases y0 : y = 0
    · have w0 : w = [] := by
        rcases hw with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
        · exact h
        · rw [y0] at h; exact absurd h (by decide)
        · rw [y0] at h; simp at h
      rw [ite_eq_left (bT y0), ite_eq_left w0]
      have K1 : (t.drop j.toNat).getD 1 0 = bget t (j + 1) := getD_drop t j 1 (add1 (by omega))
      have K2 : (t.drop j.toNat).getD 2 0 = bget t (j + 2) := getD_drop t j 2 (add2 (by omega))
      refine IH _ _ _ _ ?_
      unfold inp1; rw [K0, K1, K2]
      by_cases k8 : bget t j = 8
      case neg => simp [k8, Sb]
      by_cases k37 : bget t (j + 1) = 37
      · by_cases k38 : bget t (j + 2) = 38
        · simp only [k8, k37, k38, beq_self_eq_true, ite_true, and_self]
          exact .inr (.inr ⟨a1, a2, sA.symm⟩)
        · simp [k8, k37, k38, Sb]
      by_cases k4 : bget t (j + 1) = 4 <;> simp [k8, k37, k4, Sb]
    have w0 : w ≠ [] := by
      rcases hw with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h1, h2, h⟩
      · exact absurd h y0
      · rw [h]; simp
      · rw [h]; exact slice_ne h1 h2
    rw [ite_eq_right (bN y0), ite_eq_right w0, ← IH _ _ _ _ hw]
    have X5 : (A == w) = (t150 t i j x y == 1) := by
      rcases hw with ⟨h, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨q1, q2, rfl⟩
      · exact absurd h y0
      · have e : j - i ≠ 0 := by intro e; have := congrArg UInt64.toNat e; rw [subU (by omega)] at this; simp at this; omega
        rw [show t150 t i j 1 1 = 0 by unfold t150; exact ite_eq_right (by simpa using e)]
        have := a.hd; rw [q] at this
        rw [show (A == [4]) = false by rw [beq_eq_false_iff_ne]; rintro rfl; simp at this]; rfl
      · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, t150_eq t _ _ _ _ L (by omega) a2 (by omega) q2, sA]
    have P5 : ((if (p == 9) = true then k1 else if (p == 33) = true then 1 else if (p == 34) = true then 1 else if (p == 19) = true then 1 else if (p == 13) = true then 1 else 0) == 1) = ([9, 33, 34, 19, 13] : W).contains p := by
      by_cases q1 : p = 9
      · subst q1; rfl
      by_cases q2 : p = 33
      · subst q2; rfl
      by_cases q3 : p = 34
      · subst q3; rfl
      by_cases q4 : p = 19
      · subst q4; rfl
      by_cases q5 : p = 13
      · subst q5; rfl
      simp [q1, q2, q3, q4, q5]
    have R5 : ((if (j == bsize t) = true then 1 else if (bget t j == 34) = true then 1 else if (bget t j == 18) = true then 1 else if (bget t j == 13) = true then 1 else if (bget t j == 1) = true then 1 else 0 : UInt64) == 1) =
        (t.drop j.toNat == [] || ([34, 18, 13, 1] : W).contains ((t.drop j.toNat).headD 0)) := by
      by_cases c : j.toNat = t.length
      · have : j = bsize t := UInt64.toNat_inj.1 (by rw [bsize_toNat L]; exact c)
        rw [ite_eq_left (bT this), List.drop_eq_nil_of_le (by omega)]; rfl
      · have n1 : j ≠ bsize t := fun x => c (by rw [x, bsize_toNat L])
        rw [ite_eq_right (bN n1), head_bget t _ (by omega)]
        by_cases q1 : bget t j = 34
        · rw [q1]; rfl
        by_cases q2 : bget t j = 18
        · rw [q2]; rfl
        by_cases q3 : bget t j = 13
        · rw [q3]; rfl
        by_cases q4 : bget t j = 1
        · rw [q4]; rfl
        simp [q1, q2, q3, q4]
    rw [X5, ← P5, ← R5]
    generalize ((if (p == 9) = true then k1 else if (p == 33) = true then 1 else if (p == 34) = true then 1 else if (p == 19) = true then 1 else if (p == 13) = true then 1 else 0) == 1) = b1
    generalize (t150 t i j x y == 1) = d0
    generalize (j == bsize t) = d1
    generalize (bget t j == 34) = d2
    generalize (bget t j == 18) = d3
    generalize (bget t j == 13) = d4
    generalize (bget t j == 1) = d5
    cases b1 <;> cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> cases d4 <;> cases d5 <;> simp
/-- **`t423` is `anyBare`** -/
theorem t423_eq (L : t.length < 16777216) (n f : Nat) (i : UInt64) (h1 : t.length - i.toNat < n) (h2 : t.length - i.toNat < f) (h3 : i.toNat ≤ t.length) : (t423 n t 0 0 0 i == 1) = anyBare f (t.drop i.toNat) :=
  bare1_eq L n f 0 0 0 i [] (.inl ⟨rfl, rfl⟩) h1 h2 h3

/-- `t428` is `occ` -/
theorem t428_eq (L : t.length < 16777216) {k : UInt64} (hk : k ≠ 0) : ∀ (n f : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → (t428 n t i k == 1) = occ (nm k) f (t.drop i.toNat)
  | 0, _, _, h, _, _ => by omega
  | _, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, h1, h2, h3 => by
    simp only [t428, occ]
    rcases tok_at L i with ⟨c0, sn⟩ | ⟨c0, -, a1, a2, A, a, sp, sA⟩
    · rw [ite_eq_left (bT c0), sn]; rfl
    rw [ite_eq_right (bN c0), sp]
    dsimp only
    have T := t400_eq L (i := i) (c := k) hk
    have P : (nm k).isPrefixOf (t.drop i.toNat) = (A == nm k) := by
      rw [show t.drop i.toNat = A ++ t.drop (t147 t i).toNat by rw [← sA]; exact DsSpec.slice_app (Nat.le_of_lt a1), tk_pfx ⟨by simp [nm], fun r => by simp [nm, splitTok, identTok]⟩ (at_tk a)]
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
    rw [← t428_eq L hk n f (t147 t i) (by omega) (by omega) a2, ← P, ← T]
    by_cases q : t400 t i = k <;> simp [q]

theorem t425_eq (k a : UInt64) (o : Buf) : t425 k a o = o ++ bnd (nm k) (if a = 37 then [37, 38] else [a]) := by
  unfold t425; by_cases q : a = 37 <;> simp [q, t280_nm, bnd, bpush]
theorem t426_eq (k a : UInt64) (o : Buf) : t426 k a o = o ++ cat (nm k) (if a = 37 then [37, 38] else [a]) := by
  unfold t426 cat
  simp only [t280_nm, t281_eq, t425_eq, t297_eq]
  simp [bpush, bnd, O, PUT, ZERO, ONE, mat, N, nm]
theorem t427_eq (a k b : UInt64) (o : Buf) : t427 a k b o = o ++ app (nm a) (nm k) (if b = 37 then [37, 38] else [b]) := by
  unfold t427 app
  simp only [t280_nm, t281_eq, t425_eq]
  simp [bpush, bnd, O, ZERO]

/-- **`t433` is `pre`** -/
theorem t433_eq (L : t.length < 16777216) (p : Buf) : t433 t p = p ++ pre t := by
  unfold t433 pre
  have O : ∀ k : UInt64, k ≠ 0 → (t428 16777216 t 0 k == 1) = occ (nm k) (t.length + 1) t := fun k hk => by have := t428_eq L hk 16777216 (t.length + 1) 0 (by simp; omega) (by simp) (by simp); simpa using this
  dsimp only
  rw [show APP = nm 97 from rfl, show API = nm 106 from rfl, show CAI = nm 108 from rfl, show CAT = nm 107 from rfl, show NIL = nm 101 from rfl]
  simp only [← O 97 (by decide), ← O 106 (by decide), ← O 108 (by decide), ← O 101 (by decide)]
  generalize t428 16777216 t 0 97 = a
  generalize t428 16777216 t 0 106 = b
  generalize t428 16777216 t 0 108 = c
  generalize t428 16777216 t 0 101 = d
  by_cases a1 : a = 1 <;> by_cases b1 : b = 1 <;> by_cases c1 : c = 1 <;> by_cases d1 : d = 1 <;> simp [a1, b1, c1, d1, t426_eq, t427_eq, t280_nm, bpush]

end BldSpec
