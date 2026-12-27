/- Nano/Lexer/TypBody: a body with its parameters (`t239`) against `TypSpec.body`. -/
import Nano.Lexer.TypLoop
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-- a name with its type: the row `x p`; the name need not be fresh or without dots -/
def BindR (t : Buf) (P : List UInt64) (q : W × Nat) (x p : UInt64) : Prop := 0 < x.toNat ∧ (∃ m r, q.1 = 14 :: m ∧ identTok (t.drop x.toNat) = some (m, r)) ∧ TyR P q.2 p

/-- a buffer that is too long stays too long: rejected -/
theorem t230_big {B : Nat} (n : Nat) (u o : Buf) (h : 16777300 < u.length) (hu : u.length + 1 < B) (hB : B ≤ 2 ^ 62) : BadB B (t230 n t u o).1 := by
  cases n with
  | zero => exact bad_push hu
  | succ n =>
    have e : (bsize u).toNat = u.length := by simp [bsize]; omega
    have : 16777216 < bsize u - 10 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp; omega), e]; simp; omega
    rw [t230_eq]; simp only [this, ite_true, ite_self, beq_self_eq_true]; exact bad_push hu
theorem t239_big {B : Nat} (hB : B ≤ 2 ^ 62) (c i : UInt64) : ∀ (n : Nat) (u o : Buf) (h a b : UInt64), 16777300 < u.length → u.length + 4 * n + 12 < B → BadB B (t239 n t h a b c i u o).1
  | 0, u, o, h, a, b, _, h2 => bad_push (by omega)
  | n + 1, u, o, h, a, b, h1, h2 => by
    simp only [t239]
    split
    · split
      · exact t239_big hB c i n _ _ _ _ _ (by rw [t205_eq]; simp; omega) (by rw [t205_eq]; simp; omega)
      · exact bad_push (by omega)
    · exact t230_big _ _ _ (by simp [t205_eq, bpush]; omega) (by simp [t205_eq, bpush]; omega) hB

/-- from the position 0: rejected -/
theorem t239_zero {B : Nat} (hB : B ≤ 2 ^ 62) (c : UInt64) : ∀ (n : Nat) (u o : Buf) (h a b : UInt64), u.length + 4 * n + 12 < B → BadB B (t239 n t h a b c 0 u o).1
  | 0, u, o, h, a, b, h2 => bad_push (by omega)
  | n + 1, u, o, h, a, b, h2 => by
    simp only [t239]
    split
    · split
      · exact t239_zero hB c n _ _ _ _ _ (by rw [t205_eq]; simp; omega)
      · exact bad_push (by omega)
    · have E : (bpush (bpush (bpush (bpush (bpush (bpush (t205 u 0 1 0 0) 0) h) c) 0) 0) 0) = (u ++ [0, 1, 0, 0, 0, h, c, 0, 0]) ++ [0] := by simp [t205_eq, bpush]
      rw [E]
      rcases Nat.lt_or_ge 16777300 u.length with big | small
      · exact t230_big _ _ _ (by simp; omega) (by simp; omega) hB
      · exact t230_bad _ _ _ ⟨_, rfl⟩ (by simp) (by simp; omega) (by simp; omega)

theorem t239_ok (ht : Txt t) {c i b : UInt64} {res : Nat} (hc : TyR P res c) (hi : i.toNat ≤ t.length) :
    ∀ (n : Nat) (bs : List (W × Nat)) (u : Buf) (o : W) (h a : UInt64) (env : List (W × Nat)), World t ss P u → Rows (BindR t P) u a b bs → Scope t ss P ds u h env →
    h.toNat < 33554432 → 4 ≤ u.length → bs.length < n → n ≤ 16777216 → u.length < 33554432 →
    LoopOk t ss ds u o i
      (if (bs.all fun b => okVar ss b.1) = true then
        (expr ss ds (2 * (t.drop i.toNat).length + 2) { env := bs.reverse ++ env, stk := [⟨.body, 0, 0, false⟩], e := res, c := 0, l := false } (t.drop i.toNat)).map
          fun (w, r) => ((bs.map fun b => splitW ss b.2 b.1).flatten ++ w, r) else none)
      (t239 n t h a b c i u o)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hn, _, _ => by omega
  | n + 1, bs, u, o, h, a, env, Wd, R, Sc, hh, h4, hn, hn', hu => by
    have L := ht.1
    rcases Nat.lt_or_ge 16777300 u.length with big | small
    · exact .inl (t239_big (by omega) c i (n + 1) u o h a b big (by omega))
    have LL := R.lt hu
    simp only [t239]
    cases bs with
    | nil =>
      have : ¬ a < b := by cases R; simp [UInt64.lt_iff_toNat_lt]
      simp only [this, ite_false, List.all_nil, ite_true, List.reverse_nil, List.nil_append, List.map_nil, List.flatten_nil]
      have E : (bpush (bpush (bpush (bpush (bpush (bpush (t205 u 0 1 0 0) 0) h) c) 0) 0) i) = u ++ [0, 1, 0, 0, 0, h, c, 0, 0, i] := by simp [t205_eq, bpush]
      rw [E]
      have z : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
      have A : At (u ++ [0, 1, 0, 0, 0, h, c, 0, 0, i]) (UInt64.ofNat u.length).toNat [0, 1, 0, 0, 0, h, c, lb false, 0, i] := at_last z
      have R : Rep t ss P ds (u ++ [0, 1, 0, 0, 0, h, c, 0, 0, i]) { env := env, stk := [⟨.body, 0, 0, false⟩], e := res, c := 0, l := false } i :=
        ⟨by simp, _, 0, by simp; omega, .body A (Sc.app _) hh (.inr hc) rfl (by simp), .inl ⟨rfl, rfl⟩, by rw [z]; exact At.right (a := [0, 1, 0, 0, 0, h, c, 0]) (at_end _ _)⟩
      have K := t230_ok (ds := ds) ht 16777216 _ o _ i (2 * (t.drop i.toNat).length + 2) (Wd.app _) R ⟨⟨by simp, trivial, trivial⟩, fun h => absurd rfl h⟩ (by simp; omega) hi (by simp; omega)
      rcases K with K | ⟨w, ext, v, j, a1, a2, a3, a4, a5, a6, a7⟩
      · exact .inl K
      · exact .inr ⟨w, [0, 1, 0, 0, 0, h, c, 0, 0, i] ++ ext, v, j, by rw [a1]; rfl, a2, by rw [a3, List.append_assoc], a4, a5, a6, a7⟩
    | cons q bs =>
      obtain ⟨nm, cn⟩ := q
      cases R with | cons R1 R2 R3 =>
      rename_i x p
      obtain ⟨x0, ⟨m, r, hm, im⟩, T⟩ := R2
      simp only at hm T; subst hm
      have ab : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at LL; omega
      have v0 := R1.rd0 (by simp); have v1 := R1.rd hu 1 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at v0 v1
      simp only [ab, ite_true, v0, v1, t211_ok L hu x0 im Sc hh, beq_iff_eq]
      by_cases ok : okVar ss (14 :: m) = true
      · simp only [ok, ite_true]
        obtain ⟨_, _, _, _, _, a0, a1, a2', a3, S1, -, -, -, -, S2, -, -, S3, S4⟩ := T.trow Wd
        have w8 := S1.rd (by omega) 8 (by simp); have w9 := S1.rd (by omega) 9 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w8 w9
        rw [w8, w9, t208_eq L hu ⟨m, _, rfl, im⟩ (s := none) rfl _ _ _ _ _ (by omega) S2 S3, ← splitW_eq, t205_eq, show bsize u = UInt64.ofNat u.length from rfl]
        have Nx : Nm t x (14 :: m) := ⟨m, _, rfl, im, pieces_one im (by simpa [okVar] using (Bool.and_eq_true_iff.1 ok).2)⟩
        have IH := t239_ok ht hc hi n bs (u ++ [h, x, 0, p]) (o ++ splitW ss cn (14 :: m)) (UInt64.ofNat u.length) (a + 2) ((14 :: m, cn) :: env) (Wd.app _) (R3.app _)
          (scope_cons (by omega) h4 Sc Nx (by simpa [okVar] using (Bool.and_eq_true_iff.1 ok).1) T) (by simp; omega) (by simp) (by simpa using hn) (by omega) (by simp; omega)
        rcases IH with K | ⟨w, ext, v, j, a1, a2, a3, a4, a5, a6, a7⟩
        · exact .inl K
        · refine .inr ⟨splitW ss cn (14 :: m) ++ w, [h, x, 0, p] ++ ext, v, j, ?_, by rw [a2, List.append_assoc], by rw [a3, List.append_assoc], a4, a5, a6, a7⟩
          simp only [List.all_cons, ok, Bool.true_and, List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons, List.flatten_cons]
          split at a1
          · rename_i h; simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at a1 ⊢
            obtain ⟨x1, x2, x3, x4, x5⟩ := a1
            simp only [h, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
            exact ⟨x1, x2, x3, by rw [← x4], x5⟩
          · cases a1
      · simp only [ok]; exact .inl (bad_push (by omega))
end TypSound
