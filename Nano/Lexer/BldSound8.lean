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

/-- **`t423` is `anyBare`** -/
theorem t423_eq (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < f → i.toNat ≤ t.length → (t423 n t i == 1) = anyBare f (t.drop i.toNat)
  | 0, _, _, h, _, _ => by omega
  | _, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, h1, h2, h3 => by
    simp only [t423, anyBare]
    by_cases hl : i < bsize t
    case neg =>
      have l := (not_congr (lt_bsize L)).1 hl
      rw [ite_eq_right hl, List.drop_eq_nil_of_le (by omega), ite_eq_left rfl]; rfl
    have l := (lt_bsize L).1 hl
    rw [ite_eq_left hl, ite_eq_right (show ¬ t.drop i.toNat = [] by rw [head_bget t i l]; simp)]
    have Z : ∀ (a : UInt64) (q : Nat), (a ≠ 0 ∨ (a.toNat < t.length ∧ bget t a ≠ 1 ∧ bget t a ≠ 1)) → a.toNat ≤ t.length → t.length - a.toNat < q → t140 16777216 t a 1 0 = 0 → upto 1 q (t.drop a.toNat) 0 = none := by
      intro a q g0 g1 g2 g3; exact t140_zero L (by decide) (by decide) 16777216 q a 0 g0 g1 (by omega) g2 (by simp) g3
    by_cases k : bget t i = 1
    · have ei := add1 (p := i) (by omega)
      rw [ite_eq_left (bT k), ite_eq_left (bT k), (head_drop t i 1 (by decide)).2 k, ite_eq_left rfl, tail_drop L l]
      by_cases e0 : t140 16777216 t (i + 1) 1 0 = 0
      · rw [ite_eq_left (bT e0), Z (i + 1) _ (.inl (by intro x; rw [x] at ei; simp at ei)) (by omega) (by simp; omega) e0]; rfl
      obtain ⟨e1, e2, e3⟩ := t140_sound 1 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t (i + 1) 0 L (by omega) (by simp; omega) (by simp) e0
      have EP := t140_path L 1 16777216 (i + 1) 0 e0
      rw [show (0 : UInt64).toNat = 0 from rfl] at e3
      rw [ite_eq_right (bN e0), e3]
      generalize t140 16777216 t (i + 1) 1 0 = e at *
      dsimp only
      have ld : (slice t (i + 1).toNat e.toNat).length = e.toNat - (i + 1).toNat := slice_len e1 e2
      rw [show t6 16777216 t (i + 1) e bnew = slice t (i + 1).toNat e.toNat by rw [t6_eq _ t _ _ _ L e2 (by omega) (by omega)]; rfl, ← t423_eq L n f e (by omega) (by omega) e2]
      have X := t417_eq L EP e2 16777216 ((slice t (i + 1).toNat e.toNat).length + 1) (by omega) (by omega) (by omega)
      generalize t417 16777216 t (i + 1) e = x at *
      generalize inp ((slice t (i + 1).toNat e.toNat).length + 1) (slice t (i + 1).toNat e.toNat) = xw at *
      have X2 : (xw = [] ∧ ¬ x - (i + 1) < (if (x == 0) = true then i + 1 else t0 t x) - (i + 1)) ∨
          ((x - (i + 1)).toNat < ((if (x == 0) = true then i + 1 else t0 t x) - (i + 1)).toNat ∧ ((if (x == 0) = true then i + 1 else t0 t x) - (i + 1)).toNat ≤ (slice t (i + 1).toNat e.toNat).length ∧
            xw = slice (slice t (i + 1).toNat e.toNat) (x - (i + 1)).toNat ((if (x == 0) = true then i + 1 else t0 t x) - (i + 1)).toNat) := by
        rcases X with ⟨x1, x2⟩ | ⟨x1, x2, x3, x4, x5⟩
        · refine .inl ⟨x2, ?_⟩
          rw [ite_eq_left (bT x1), UInt64.sub_self, UInt64.lt_iff_toNat_lt]; simp
        · rw [ite_eq_right (bN x4)]
          have s1 : (x - (i + 1)).toNat = x.toNat - (i + 1).toNat := subU x1
          have s2 : (t0 t x - (i + 1)).toNat = (t0 t x).toNat - (i + 1).toNat := subU (by omega)
          refine .inr ⟨by omega, by omega, ?_⟩
          rw [x5, s1, s2]; unfold slice; rw [List.drop_take, List.take_take, List.drop_drop]; congr 1; omega; congr 1; omega
      have B := t418_eq (t := slice t (i + 1).toNat e.toNat) (by omega) X2 16777216 ((slice t (i + 1).toNat e.toNat).length + 1) 0 0 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) (by simp) (by simp)
      rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at B
      rw [← B]
      by_cases q : t418 16777216 (slice t (i + 1).toNat e.toNat) (x - (i + 1)) ((if (x == 0) = true then i + 1 else t0 t x) - (i + 1)) 0 0 = 1
      · rw [ite_eq_left (bT q), q]; rfl
      · rw [ite_eq_right (bN q), bF q]; simp
    · have k' : ¬ (t.drop i.toNat).head? = some 1 := fun c => k ((head_drop t i 1 (by decide)).1 c)
      rw [ite_eq_right (bN k), ite_eq_right (bN k), ite_eq_right k']
      by_cases e0 : t140 16777216 t i 1 0 = 0
      · rw [ite_eq_left (bT e0), Z i _ (.inr ⟨l, k, k⟩) h3 (by simp) e0]; rfl
      have e4 := path_fst L l k rfl e0
      obtain ⟨e1, e2, e3⟩ := t140_sound 1 (by decide) (by decide) 16777216 ((t.drop i.toNat).length + 1) t i 0 L h3 (by simp) (by simp) e0
      rw [show (0 : UInt64).toNat = 0 from rfl] at e3
      rw [ite_eq_right (bN e0), e3]
      dsimp only
      rw [show ((t.drop i.toNat).head? == some 1) = false by simpa using k', ← t423_eq L n f _ (by omega) (by omega) e2]; rfl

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
