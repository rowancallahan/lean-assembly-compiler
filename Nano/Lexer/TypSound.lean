/- Nano/Lexer/TypSound: the types stage `C.t255` (Typ.lean) meets its rules `TypSpec.tyDs`.  PARTIAL: the relations between the
buffer `u` and the state of the rules, the shared lemmas, and one step (`t228_letv`, the end of a `let` value).  The parts
8 to 11 (arguments, `⟨ ⟩`, `{ }`, `{ q with }`) are still `True` in `KR`. -/
import Nano.Lexer.DsSound
import Nano.Lexer.Typ
import Nano.Lexer.TypSpec
namespace TypSound
open C DsSpec TypSpec

/-! ### the append-only buffer: `At u p ws`: the words `ws` are at position `p` -/
def At (u : Buf) (p : Nat) (ws : W) : Prop := ∃ a b, u = a ++ ws ++ b ∧ a.length = p

theorem At.app {u : Buf} {p ws} (h : At u p ws) (w : W) : At (u ++ w) p ws := by
  obtain ⟨a, b, rfl, h⟩ := h; exact ⟨a, b ++ w, by simp, h⟩
theorem At.get {u : Buf} {p : Nat} {ws : W} (h : At u p ws) (k : Nat) (hk : k < ws.length) : u.getD (p + k) 0 = ws.getD k 0 := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right, List.getElem?_append_left, hk]
theorem At.lt {u : Buf} {p : Nat} {ws : W} (h : At u p ws) : p + ws.length ≤ u.length := by
  obtain ⟨a, b, rfl, rfl⟩ := h; simp
/-- reading word `k` of a row at `r` -/
theorem At.rd {u : Buf} {r : UInt64} {ws : W} (h : At u r.toNat ws) (hu : u.length < 33554432) (k : UInt64) (hk : k.toNat < ws.length) :
    bget u (r + k) = ws.getD k.toNat 0 := by
  have := h.lt
  rw [BufL.bget_eq_getD, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact h.get _ hk
theorem At.rd0 {u : Buf} {r : UInt64} {ws : W} (h : At u r.toNat ws) (hk : 0 < ws.length) : bget u r = ws.getD 0 0 := by
  rw [BufL.bget_eq_getD]; exact h.get 0 hk
theorem at_end (u ws : W) : At (u ++ ws) u.length ws := ⟨u, [], by simp, rfl⟩

/-! ### the relations (all persist when words are appended) -/
section
variable (t : Buf) (ss : List S)
/-- the name `n` stands at `x` (behind its 14) -/
def Nm (x : UInt64) (n : W) : Prop := ∃ m r, n = 14 :: m ∧ identTok (t.drop x.toNat) = some (m, r)
/-- the `let`s that split a variable of the type `c` -/
def spl (c : Nat) : W := match row ss c with | some s => s.split | none => []
/-- `p` is the row of the type `c` (of this row, the sample uses only the split template) -/
def TyR (u : Buf) (c : Nat) (p : UInt64) : Prop := c ≠ 0 ∧ p ≠ 0 ∧ ∃ q x k a b a0 a1 a2 a3 : UInt64,
  At u p.toNat [q, x, k, p, a, b, a0, a1, a2, a3] ∧ At u a2.toNat (spl ss c) ∧ a3.toNat = a2.toNat + (spl ss c).length
def ExR (u : Buf) (e : Nat) (p : UInt64) : Prop := (e = 0 ∧ p = 0) ∨ TyR ss u e p
inductive Env (u : Buf) (g : UInt64) : UInt64 → List (W × Nat) → Prop
  | nil : Env u g g []
  | cons {h h' x p n c env} : At u h.toNat [h', x, 0, p] → h ≠ 0 → Nm t x n → TyR ss u c p → Env u g h' env → Env u g h ((n, c) :: env)
def KR (u : Buf) : K → UInt64 → UInt64 → UInt64 → UInt64 → Prop
  | .body, g, _, _, _ => g = 1
  | .letv x, g, a, _, _ => g = 2 ∧ Nm t a x
  | .letp x y, g, a, b, _ => g = 3 ∧ Nm t a x ∧ Nm t b y
  | .cond, g, _, _, _ => g = 4
  | .thn, g, _, _, _ => g = 5
  | .els c, g, a, _, _ => g = 6 ∧ TyR ss u c a
  | .par, g, _, _, _ => g = 7
  | _, _, _, _, _ => True   -- 8 to 11: left out of this sample
/-- the open parts from the row `r` on; `env e l`: of the innermost one -/
inductive Stk (u : Buf) (g : UInt64) : UInt64 → List (W × Nat) → Nat → Bool → List Fr → Prop
  | nil {r q a b p h ex cl cu i env e l} : At u r.toNat [q, a, b, p, 0, h, ex, cl, cu, i] → Env t ss u g h env → ExR ss u e ex →
      cl = (if l then 1 else 0) → Stk u g r env e l []
  | cons {r r' y a b p h ex cl cu i env e l k f stk} : At u r.toNat [r', y, a, b, p, h, ex, cl, cu, i] → KR t ss u k y a b p →
      Env t ss u g h env → ExR ss u e ex → cl = (if l then 1 else 0) → f.n ≤ env.length →
      Stk u g r' (env.drop (env.length - f.n)) f.e f.l stk → f.k = k → Stk u g r env e l (f :: stk)
end

variable {t : Buf} {ss : List S}
theorem TyR.app {u c p} (h : TyR ss u c p) (w : W) : TyR ss (u ++ w) c p := by
  obtain ⟨h0, h1, q, x, k, a, b, a0, a1, a2, a3, h2, h3, h4⟩ := h
  exact ⟨h0, h1, q, x, k, a, b, a0, a1, a2, a3, h2.app w, h3.app w, h4⟩
theorem ExR.app {u e p} (h : ExR ss u e p) (w : W) : ExR ss (u ++ w) e p := h.imp id (·.app w)
theorem Env.app {u g h env} (H : Env t ss u g h env) (w : W) : Env t ss (u ++ w) g h env := by
  induction H with
  | nil => exact .nil
  | cons a b c d _ ih => exact .cons (a.app w) b c (d.app w) ih
theorem KR.app {u k y a b p} (h : KR t ss u k y a b p) (w : W) : KR t ss (u ++ w) k y a b p := by
  cases k <;> simp only [KR] at h ⊢ <;> first | exact h | exact ⟨h.1, h.2.app w⟩
theorem Stk.app {u g r env e l stk} (H : Stk t ss u g r env e l stk) (w : W) : Stk t ss (u ++ w) g r env e l stk := by
  induction H with
  | nil a b c d => exact .nil (a.app w) (b.app w) (c.app w) d
  | cons a b c d e m _ f ih => exact .cons (a.app w) (b.app w) (c.app w) (d.app w) e m ih f

/-! ### the helpers, as appends -/
theorem t205_eq (u : Buf) (h x k c : UInt64) : t205 u h x k c = u ++ [h, x, k, c] := by simp [t205, bpush]
theorem t244_copy : ∀ (n : Nat) (u : Buf) (r r' : UInt64) (ws : W), ws.length ≤ n → At u r.toNat ws →
    u.length + ws.length < 33554432 → r'.toNat = r.toNat + ws.length → t244 (n + 1) bnew r r' 0 u = u ++ ws
  | n, u, r, r', [], _, _, _, h => by
    have : ¬ r < r' := by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega
    simp [t244, this]
  | 0, _, _, _, _ :: _, h, _, _, _ => by simp at h
  | n + 1, u, r, r', w :: ws, hn, A, hu, h => by
    have hl := A.lt; simp at h hn hu hl
    have e1 : (r + 1).toNat = r.toNat + 1 := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl
    have A' : At (u ++ [w]) (r + 1).toNat ws := by
      obtain ⟨a, b, e, f⟩ := A; exact ⟨a ++ [w], b ++ [w], by simp [e], by rw [e1]; simp [f]⟩
    rw [t244, ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by omega)), A.rd0 (by simp)]
    have e2 : (if ([w] ++ ws).getD 0 0 == 256 then t204 bnew 0 (bpush u 256) else bpush u (([w] ++ ws).getD 0 0)) = u ++ [w] := by
      by_cases c : w = 256 <;> simp [c, t204, bpush]
    have := t244_copy n (u ++ [w]) (r + 1) r' ws (by omega) A' (by simp; omega) (by omega)
    simp only [List.getD_cons_zero, List.cons_append, List.nil_append] at e2 ⊢; rw [e2]; simpa using this
/-- the characters of a name, without the closing 0 -/
theorem t207_eq : ∀ (n : Nat) (i : UInt64) (m r o : W), t.length < 16777216 → t.length - i.toNat < n →
    identTok (t.drop i.toNat) = some (m, r) → t207 n t i o = o ++ m.dropLast
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, i, m, r, o, ht, hn, h => by
    have hi : i.toNat < t.length := by
      rcases Nat.lt_or_ge i.toNat t.length with h' | h'
      · exact h'
      · rw [List.drop_eq_nil_of_le h'] at h; simp [identTok] at h
    rw [drop_cons' hi] at h
    have e : t207 (n + 1) t i o = if (t.getD i.toNat 0 == 0) = true then o else
      t207 n t (i + 2) (bpush (bpush o (t.getD i.toNat 0)) (t.getD (i + 1).toNat 0)) := rfl
    rw [e]
    by_cases h0 : t.getD i.toNat 0 = 0
    · rw [h0] at h ⊢; simp [identTok] at h; simp [← h.1]
    · rcases Nat.lt_or_ge (i.toNat + 1) t.length with hi1 | hi1
      · rw [drop_cons' hi1] at h
        by_cases h1 : t.getD i.toNat 0 = 1
        · rw [h1] at h
          simp only [identTok, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
          obtain ⟨m', r', h, rfl, rfl⟩ := h
          have ne : m' ≠ [] := by intro e; subst e; revert h; generalize t.drop _ = l; intro h; unfold identTok at h; split at h <;> simp at h
          rw [ite_eq_right (by simpa using h0), t207_eq n (i + 2) m' r' _ ht (by rw [add2 (by omega)]; omega) (by rw [add2 (by omega)]; exact h)]
          rw [add1 (by omega), h1, List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil ne]; simp [bpush]
        · exfalso; revert h; generalize t.getD i.toNat 0 = k at h0 h1; intro h; unfold identTok at h; split at h <;> simp_all
      · exfalso; rw [List.drop_eq_nil_of_le hi1] at h; revert h; generalize t.getD i.toNat 0 = k at h0; intro h; unfold identTok at h; split at h <;> simp_all
theorem t208_go : ∀ (k : Nat) (u : Buf) (a b i : UInt64) (T n o : W), T.length < k → At u a.toNat T → b.toNat = a.toNat + T.length →
    u.length < 16777216 → t.length < 16777216 → Nm t i n → t208 k t u a b i 0 o = o ++ sub n T
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | k + 1, u, a, b, i, [], n, o, _, _, h, _, _, _ => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega
    simp [t208, this, sub]
  | k + 1, u, a, b, i, w :: T, n, o, hk, A, h, hu, ht, N => by
    have hl := A.lt; simp at h hk hl
    have A' : At u (a + 1).toNat T := by
      obtain ⟨x, y, e, f⟩ := A; exact ⟨x ++ [w], y, by simp [e], by rw [add1 (by omega)]; simp [f]⟩
    rw [t208, ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by omega)), A.rd0 (by simp),
      t208_go k u (a + 1) b i T n _ (by omega) A' (by rw [add1 (by omega)]; omega) hu ht N]
    obtain ⟨m, r, rfl, N⟩ := N
    have ne : m ≠ [] := by intro e; subst e; revert N; generalize t.drop _ = l; intro h; unfold identTok at h; split at h <;> simp at h
    by_cases c : w = 256
    · subst c; have e := t207_eq 16777216 i m r (o ++ [14]) ht (by omega) N
      simp [t204, e, sub, H, bpush, List.dropLast_cons_of_ne_nil ne]
    · simp [c, sub, H, bpush]
theorem t208_eq (u : Buf) (a b i : UInt64) (T n : W) (o : Buf) (h1 : At u a.toNat T) (h2 : b.toNat = a.toNat + T.length)
    (hu : u.length < 16777216) (ht : t.length < 16777216) (h3 : Nm t i n) : t208 16777216 t u a b i 0 o = o ++ sub n T :=
  t208_go _ u a b i T n o (by have := h1.lt; omega) h1 h2 hu ht h3

/-- the state: the last row, `i` the position of `ts` -/
structure Rep (t : Buf) (ss : List S) (u : Buf) (g : UInt64) (s : St) (i : UInt64) : Prop where
  len : 10 ≤ u.length
  stk : Stk t ss u g (UInt64.ofNat (u.length - 10)) s.env s.e s.l s.stk
  c : ExR ss u s.c (u.getD (u.length - 2) 0)
  i : u.getD (u.length - 1) 0 = i

/-- `t210`: the part of row `r` again, with another environment, expected type and type -/
theorem t210_rep {u g r env e l stk h ex env' e' c' cu i} (hu : u.length < 16777216) (H : Stk t ss u g r env e l stk)
    (h1 : Env t ss u g h env') (h2 : ExR ss u e' ex) (h3 : ExR ss u c' cu)
    (hd : ∀ f fs, stk = f :: fs → f.n ≤ env.length → f.n ≤ env'.length ∧ env'.drop (env'.length - f.n) = env.drop (env.length - f.n)) :
    ∃ w, t210 u r h ex cu i = u ++ w ∧ Rep t ss (u ++ w) g ⟨env', stk, e', c', l⟩ i := by
  have go : ∀ {q y a b p h0 ex0 cl cu0 i0}, At u r.toNat [q, y, a, b, p, h0, ex0, cl, cu0, i0] →
      t210 u r h ex cu i = u ++ [q, y, a, b, p, h, ex, cl, cu, i] := by
    intro q y a b p h0 ex0 cl cu0 i0 A
    have A5 : At u r.toNat [q, y, a, b, p] := by obtain ⟨x, z, e, l⟩ := A; exact ⟨x, _, by rw [e]; simp; rfl, l⟩
    have hl := A.lt; simp at hl
    have c := t244_copy 16777215 u r (r + 5) _ (by simp) A5 (by simp; omega) (by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; rfl)
    have r7 := A.rd (by omega) 7 (by simp)
    simp only [t210, c, r7]; simp [bpush]
  have fin : ∀ ws : W, ws.length = 10 → (u ++ ws).length - 10 = u.length := fun ws h => by simp [h]
  have ofn : (UInt64.ofNat u.length).toNat = u.length := by simp; omega
  cases H with
  | nil A B C D =>
    refine ⟨_, go A, ⟨by simp, ?_, ?_, ?_⟩⟩
    · rw [fin _ rfl]; exact .nil (by rw [ofn]; exact at_end _ _) (h1.app _) (h2.app _) D
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right] using h3.app _
    · simp [List.getD_eq_getElem?_getD]
  | cons A K B C D M F E =>
    refine ⟨_, go A, ⟨by simp, ?_, ?_, ?_⟩⟩
    · rw [fin _ rfl]
      exact .cons (by rw [ofn]; exact at_end _ _) (K.app _) (h1.app _) (h2.app _) D (hd _ _ rfl M).1 (by rw [(hd _ _ rfl M).2]; exact F.app _) E
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_right] using h3.app _
    · simp [List.getD_eq_getElem?_getD]

theorem spl_sub (c : Nat) (x : W) : sub x (spl ss c) = splitW ss c x := by unfold spl splitW; cases row ss c <;> rfl

/-- the innermost part -/
theorem Stk.top {u g r env e l stk} (H : Stk t ss u g r env e l stk) : ∃ q y a b p h ex cl cu i,
    At u r.toNat [q, y, a, b, p, h, ex, cl, cu, i] ∧ Env t ss u g h env ∧ ExR ss u e ex ∧ cl = (if l then 1 else 0) := by
  cases H with
  | nil a b c d => exact ⟨_, _, _, _, _, _, _, _, _, _, a, b, c, d⟩
  | cons a k b c d _ _ _ => exact ⟨_, _, _, _, _, _, _, _, _, _, a, b, c, d⟩

/-- **the representative case**: at the `;` after the value of `let x :=` (part `letv x`), `t228` does what `oper` does.
`h10`: the row of the plain types -/
theorem t228_letv {u : Buf} {g r i : UInt64} {s : St} {x : W} {e0 n0 : Nat} {l0 : Bool} {fs : List Fr} {o : W}
    (ht : t.length < 16777216) (hu : u.length + 100 < 16777216) (hc : s.c ≠ 0) (h10 : TyR ss u 1 10)
    (hs : s.stk = ⟨.letv x, e0, n0, l0⟩ :: fs) (H : Rep t ss u g s i) (hr : r = UInt64.ofNat (u.length - 10)) :
    ∃ w, t228 t u r (bget u r) i 13 (bget u (r + 8)) (bget u (r + 1)) (bget u (r + 2)) (bget u (r + 3)) o =
        (u ++ w, o ++ ([13] ++ splitW ss s.c x)) ∧
      Rep t ss (u ++ w) g (after (back s ⟨.letv x, e0, n0, l0⟩ fs) [(x, s.c)]) (i + 1) := by
  obtain ⟨hl, hS, hC, hI⟩ := H
  have rn : r.toNat = u.length - 10 := by rw [hr]; simp; omega
  rw [← hr, hs] at hS
  cases hS with | cons A K B C D M F E =>
  rename_i r1 y a b p h ex cl cu i0 _
  cases E
  obtain ⟨hy, hx⟩ := K
  obtain ⟨q', y', a', b', p', h', ex', cl', cu', i', A', B', C', D'⟩ := F.top
  rw [A.rd0 (by simp), A.rd (by omega) 8 (by simp), A.rd (by omega) 1 (by simp), A.rd (by omega) 2 (by simp), A.rd (by omega) 3 (by simp)]
  have c8 := A.get 8 (by simp)
  rw [show r.toNat + 8 = u.length - 2 by omega] at c8
  simp only [List.getD_cons_succ, List.getD_cons_zero] at c8
  rw [c8] at hC
  have T := hC.resolve_left fun h => hc h.1
  obtain ⟨-, -, _, _, _, _, _, _, _, a2, a3, R1, R2, R3⟩ := T
  have zn : (bsize u).toNat = u.length := bsize_toNat (by omega)
  have r8 := R1.rd (by omega) 8 (by simp); have r9 := R1.rd (by omega) 9 (by simp)
  have h5 := A'.rd (by omega) 5 (by simp); have h6 := A'.rd (by omega) 6 (by simp)
  subst hy
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r8 r9 h5 h6 ⊢
  have out := t208_eq u a2 a3 _ _ x (bpush o 13) R2 R3 (by omega) ht hx
  have env : Env t ss (u ++ [h', a, 0, cu]) g (bsize u) ((x, s.c) :: s.env.drop (s.env.length - n0)) :=
    .cons (by rw [zn]; exact at_end _ _) (by intro h; rw [h] at zn; simp at zn; omega) hx (hC.resolve_left (fun h => hc h.1) |>.app _) (B'.app _)
  have ex : ExR ss (u ++ [h', a, 0, cu]) (if e0 = 0 then 1 else e0) (if ex' == 0 then 10 else ex') := by
    rcases C' with ⟨rfl, rfl⟩ | h
    · exact .inr (h10.app _)
    · rw [ite_eq_right h.1, ite_eq_right (by simpa using h.2.1)]; exact .inr (h.app _)
  obtain ⟨w, w1, w2⟩ := t210_rep (cu := 0) (c' := 0) (i := i + 1) (by simp; omega) (F.app _) env ex (.inl ⟨rfl, rfl⟩) (by
    intro f fs hf m
    dsimp only at m
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [List.length_cons, show ∀ k, f.n ≤ k → k + 1 - f.n = (k - f.n) + 1 from fun k h => by omega]
    · rfl
    · exact m)
  refine ⟨[h', a, 0, cu] ++ w, ?_, ?_⟩
  · simp only [t228, t205_eq]
    rw [r8, r9, h5, h6, out, spl_sub]
    simp only [beq_self_eq_true, ite_true]
    rw [w1]; simp [bpush]
  · rw [← List.append_assoc]; exact w2
end TypSound
