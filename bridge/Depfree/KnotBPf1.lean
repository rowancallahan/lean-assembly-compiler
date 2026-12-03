import Depfree.KnotB
import Depfree.EnvTabPf
import Depfree.ExprInternPf

/-! DEPFREE M3c pilot (B), part 1: the spine helpers `g47`, `n47`, `l47`, `v47`, `b47` and one interning build. -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Depfree
open ConLeche

/-! ## Spines, positionally: `peelE e j` drops the `j` outermost arguments, `argD e j` is the argument at depth
`j`, `rst e j` the last `j` arguments, `accL e z w` the arguments at depths `w … z-1` (innermost first). -/

def peelE : Expr → Nat → Expr
  | e, 0 => e
  | .app f _, j + 1 => peelE f j
  | e, _ + 1 => e

def argD (e : Expr) (j : Nat) : Expr :=
  match peelE e j with
  | .app _ a => a
  | _ => .bvar 0

def rst : Expr → Nat → List Expr
  | _, 0 => []
  | .app f a, j + 1 => rst f j ++ [a]
  | _, _ + 1 => []

def accL (e : Expr) (z w : Nat) : List Expr := (List.range' w (z - w)).map (argD e)

theorem nargs_app (f a : Expr) : (Expr.app f a).getAppArgs.length = f.getAppArgs.length + 1 := by
  simp [Expr.getAppArgs]

theorem peel_app {e : Expr} : ∀ {j : Nat}, j < e.getAppArgs.length → ∃ f a, peelE e j = .app f a
  | 0, h => by
    cases e <;> simp [Expr.getAppArgs] at h
    exact ⟨_, _, rfl⟩
  | j + 1, h => by
    cases e with
    | app f a => simp only [peelE]; rw [nargs_app] at h; exact peel_app (by omega)
    | _ => simp [Expr.getAppArgs] at h

theorem rst_succ : ∀ (j : Nat) (e : Expr), j < e.getAppArgs.length → rst e (j + 1) = argD e j :: rst e j
  | 0, e, h => by
    cases e <;> simp [Expr.getAppArgs] at h
    simp [rst, argD, peelE]
  | j + 1, e, h => by
    cases e <;> simp [Expr.getAppArgs] at h
    rename_i f a
    simp only [rst]
    rw [rst_succ j f (by omega)]
    simp [argD, peelE]

theorem rst_full : ∀ (e : Expr), rst e e.getAppArgs.length = e.getAppArgs
  | .app f a => by rw [nargs_app]; simp only [rst, rst_full f]; rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ => by
    simp [Expr.getAppArgs, rst]

theorem accL_succ {e : Expr} {z w : Nat} (h : w < z) : accL e z w = argD e w :: accL e z (w + 1) := by
  simp only [accL]
  rw [show z - w = (z - (w + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem accL_nil (e : Expr) (z : Nat) : accL e z z = [] := by simp [accL]

/-! ## nk's spine loops -/

variable {nms : List Name} {lits : List Literal}

/-! ## A node encodes at most one value -/

theorem LvAt_det {s : Buf} {k : Nat} {l : Level} (h : LvAt nms s k l) : ∀ {l'}, LvAt nms s k l' → l = l' := by
  induction h with
  | zero h0 => intro l' h2; cases h2 <;> first | rfl | omega
  | succ h0 _ _ ih => intro l' h2; cases h2 <;> first | omega | (rw [ih (by assumption)])
  | max h0 _ _ _ _ ih1 ih2 => intro l' h2; cases h2 <;> first | omega | (rw [ih1 (by assumption), ih2 (by assumption)])
  | imax h0 _ _ _ _ ih1 ih2 => intro l' h2; cases h2 <;> first | omega | (rw [ih1 (by assumption), ih2 (by assumption)])
  | param h0 h1 => intro l' h2; cases h2 <;> first | omega | (rename_i h3; rw [h1] at h3; cases h3; rfl)

theorem LsAt_det {s : Buf} {k : Nat} {us : List Level} (h : LsAt nms s k us) : ∀ {us'}, LsAt nms s k us' → us = us' := by
  induction h with
  | nil h0 => intro u h2; cases h2 <;> first | rfl | omega
  | cons h0 _ hu _ _ ih => intro u h2; cases h2 <;> first | omega | (rw [LvAt_det hu (by assumption), ih (by assumption)])

theorem NlAt_det {s : Buf} {k : Nat} {ns : List Name} (h : NlAt nms s k ns) : ∀ {ns'}, NlAt nms s k ns' → ns = ns' := by
  induction h with
  | nil h0 => intro u h2; cases h2 <;> first | rfl | omega
  | cons h0 h1 _ _ ih => intro u h2; cases h2 <;> first | omega | (rename_i h3 _ _; rw [h1] at h3; cases h3; rw [ih (by assumption)])

theorem PwAt_det {s : Buf} {k : Nat} {p p' : PropWhen} (h : PwAt nms s k p) (h' : PwAt nms s k p') : p = p' := by
  rcases h with ⟨h0, rfl⟩ | ⟨ns, hn, rfl⟩ <;> rcases h' with ⟨h0', rfl⟩ | ⟨ns', hn', rfl⟩
  · rfl
  · cases hn' <;> omega
  · cases hn <;> omega
  · rw [NlAt_det hn hn']

theorem ExAt_tag {s : Buf} {k : Nat} {e : Expr} (h : ExAt nms lits s k e) : w s (3 * k) = (tagX e).toNat := by
  cases h <;> simp only [tagX] <;> simpa

theorem ExAt.lam_inv {s : Buf} {k : Nat} {ty b : Expr} {m : BinderMeta} (h : ExAt nms lits s k (.lam ty b m)) :
    ExAt nms lits s (w s (3 * k + 1)) ty ∧ ExAt nms lits s (w s (3 * w s (3 * k + 2) + 1)) b ∧
      PwAt nms s (w s (3 * w s (3 * k + 2) + 2)) m.pw := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

theorem ExAt.pi_inv {s : Buf} {k : Nat} {ty b : Expr} {m : BinderMeta} (h : ExAt nms lits s k (.forallE ty b m)) :
    ExAt nms lits s (w s (3 * k + 1)) ty ∧ ExAt nms lits s (w s (3 * w s (3 * k + 2) + 1)) b ∧
      PwAt nms s (w s (3 * w s (3 * k + 2) + 2)) m.pw := by
  cases h; exact ⟨‹_›, ‹_›, ‹_›⟩

theorem ExAt_det {s : Buf} : ∀ (e : Expr) {e' : Expr} {k : Nat}, ExAt nms lits s k e → ExAt nms lits s k e' → e = e' := by
  intro e
  induction e with
  | bvar i => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
              obtain ⟨_, a⟩ := h.bvar_inv; obtain ⟨_, b⟩ := h'.bvar_inv; rw [← a, ← b]
  | fvar i ty ih => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                    obtain ⟨_, a, _, d⟩ := h.fvar_inv; obtain ⟨_, b, _, d'⟩ := h'.fvar_inv; rw [← a, ← b, ih d d']
  | sort u => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
              cases h with | sort _ _ d => cases h' with | sort _ _ d' => rw [LvAt_det d d']
  | const n us => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                  cases h with | const _ h1 _ d => cases h' with | const _ h1' _ d' =>
                  rw [h1] at h1'; cases h1'; rw [LsAt_det d d']
  | app f a ihf iha => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                       cases h with | app _ _ _ d1 d2 => cases h' with | app _ _ _ d1' d2' => rw [ihf d1 d1', iha d2 d2']
  | lam ty b m iht ihb => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                          obtain ⟨d1, d2, dp⟩ := h.lam_inv; obtain ⟨d1', d2', dp'⟩ := h'.lam_inv
                          rw [iht d1 d1', ihb d2 d2']; have := PwAt_det dp dp'; rename_i m'; cases m; cases m'; simp_all
  | forallE ty b m iht ihb => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                              obtain ⟨d1, d2, dp⟩ := h.pi_inv; obtain ⟨d1', d2', dp'⟩ := h'.pi_inv
                              rw [iht d1 d1', ihb d2 d2']; have := PwAt_det dp dp'; rename_i m'; cases m; cases m'; simp_all
  | letE ty v b iht ihv ihb => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                               cases h with | letE _ _ _ _ _ _ d1 d2 d3 => cases h' with | letE _ _ _ _ _ _ d1' d2' d3' =>
                               rw [iht d1 d1', ihv d2 d2', ihb d3 d3']
  | lit l => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
             cases h with | lit _ h1 => cases h' with | lit _ h1' => rw [h1] at h1'; cases h1'; rfl
  | proj sn i e ih => intro e' k h h'; have t1 := ExAt_tag h; have t2 := ExAt_tag h'; cases e' <;> simp [tagX] at t1 t2 <;> try omega
                      obtain ⟨_, _, _, _, a4, a5, d⟩ := h.proj_inv; obtain ⟨_, _, _, _, b4, b5, d'⟩ := h'.proj_inv
                      rw [a4] at b4; cases b4; rw [← a5, ← b5, ih d d']

theorem ExIn_det {s : Buf} {k : Nat} {e e' : Expr} (h : ExIn nms lits s k e) (h' : ExIn nms lits s k e') : e = e' :=
  ExAt_det e h.1 h'.1

theorem g47_run {s : Buf} (hs : s.length < 2 ^ 64) :
    ∀ (n : Nat) (x j : UInt64) (e : Expr), ExIn nms lits s x.toNat e → j.toNat < n →
      j.toNat ≤ e.getAppArgs.length → ExIn nms lits s (g47 n s x j).toNat (peelE e j.toNat)
  | 0, x, j, e, hx, hn, _ => absurd hn (by omega)
  | n + 1, x, j, e, hx, hn, hj => by
    simp only [g47]
    by_cases h0 : j = 0
    · subst h0; simpa [peelE] using hx
    · simp only [show (j == 0) = false by simpa using h0, Bool.false_eq_true, if_false]
      have hj0 : j.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
      obtain ⟨f, a, rfl⟩ : ∃ f a, e = .app f a := by
        cases e <;> simp [Expr.getAppArgs] at hj <;> first | omega | exact ⟨_, _, rfl⟩
      rw [rdX_tag hx hs]
      simp only [tagX, beq_self_eq_true, if_true]
      have hc := (app_child hx hs).1
      have hj1 : (j - 1).toNat = j.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le]; · simp
        · rw [UInt64.le_iff_toNat_le]; simp; omega
      have := g47_run hs n _ (j - 1) f hc (by omega) (by rw [hj1]; simp [nargs_app] at hj; omega)
      rw [hj1] at this
      obtain ⟨k, hk⟩ : ∃ k, j.toNat = k + 1 := ⟨j.toNat - 1, by omega⟩
      rw [hk] at this ⊢; simpa [peelE] using this

/-- the argument node at depth `j` -/
theorem arg_run {s : Buf} (hs : s.length < 2 ^ 64) {x j : UInt64} {e : Expr} (hx : ExIn nms lits s x.toNat e)
    (hj : j.toNat < e.getAppArgs.length) (hn : j.toNat < 4294967296) :
    ExIn nms lits s (bget s (3 * g47 4294967296 s x j + 2)).toNat (argD e j.toNat) := by
  have hg := g47_run hs 4294967296 x j e hx hn (by omega)
  obtain ⟨f, a, hfa⟩ := peel_app hj
  rw [hfa] at hg
  have := (app_child hg hs).2
  simpa [argD, hfa] using this

theorem n47_run {s : Buf} (hs : s.length < 2 ^ 64) :
    ∀ (n : Nat) (x c : UInt64) (e : Expr), ExIn nms lits s x.toNat e → n47 n s x c ≠ U →
      e.getAppArgs.length < n ∧ n47 n s x c = c + UInt64.ofNat e.getAppArgs.length
  | 0, x, c, e, hx, h => absurd rfl h
  | n + 1, x, c, e, hx, h => by
    simp only [n47, rdX_tag hx hs] at h ⊢
    by_cases h11 : tagX e = 11
    · obtain ⟨f, a, rfl⟩ := tag_app h11
      simp only [tagX, beq_self_eq_true, if_true] at h ⊢
      obtain ⟨i1, i2⟩ := n47_run hs n _ (c + 1) f (app_child hx hs).1 h
      refine ⟨by simp [nargs_app]; omega, ?_⟩
      rw [i2, nargs_app]; simp [UInt64.add_assoc, UInt64.add_comm 1]
    · have hne : (tagX e == 11) = false := by simpa using h11
      simp only [hne, Bool.false_eq_true, if_false]
      rw [(notapp_fn h11).2]; simp

theorem l47_run {s : Buf} (hs : s.length < 2 ^ 64) :
    ∀ (n : Nat) (x c : UInt64) (us : List Level), LsIn nms s x.toNat us → l47 n s x c ≠ U →
      l47 n s x c = c + UInt64.ofNat us.length ∧ us.length < n
  | 0, x, c, us, hx, h => absurd rfl h
  | n + 1, x, c, us, hx, h => by
    have r := rdx hx.2 hs
    cases us with
    | nil =>
      have h9 : w s (3 * x.toNat) = 9 := by cases hx.1; assumption
      have : bget s (3 * x) = 9 := toU (by rw [r.1, h9]) (by decide)
      simp only [l47, this] at h ⊢; simp
    | cons u us =>
      have h10 : w s (3 * x.toNat) = 10 ∧ w s (3 * x.toNat + 2) < x.toNat ∧ LsAt nms s (w s (3 * x.toNat + 2)) us := by
        cases hx.1; exact ⟨by assumption, by assumption, by assumption⟩
      have : bget s (3 * x) = 10 := toU (by rw [r.1, h10.1]) (by decide)
      simp only [l47, this, beq_self_eq_true, if_true] at h ⊢
      have ht : LsIn nms s (bget s (3 * x + 2)).toNat us := ⟨by rw [r.2.2]; exact h10.2.2, by rw [r.2.2]; have := hx.2; omega⟩
      obtain ⟨i1, i2⟩ := l47_run hs n _ (c + 1) us ht h
      rw [i1]
      exact ⟨by simp [UInt64.add_assoc, UInt64.add_comm 1], by simp; omega⟩

/-- `v47` pushes `accL` -/
theorem v47_run {s : Buf} (hs : s.length < 2 ^ 64) {x : UInt64} {e : Expr} (hx : ExIn nms lits s x.toNat e) :
    ∀ (n : Nat) (j r0 : UInt64) (vb : Buf), r0.toNat ≤ e.getAppArgs.length → r0.toNat < 4294967296 →
      r0.toNat - j.toNat ≤ n →
      ∃ ids, v47 n s x j r0 vb = vb ++ ids ∧ ExL nms lits s ids (accL e r0.toNat j.toNat)
  | 0, j, r0, vb, h1, h2, h3 => ⟨[], by simp [v47], by
      have : r0.toNat - j.toNat = 0 := by omega
      simp only [accL, this, List.range'_zero, List.map_nil]; exact .nil⟩
  | n + 1, j, r0, vb, h1, h2, h3 => by
    simp only [v47]
    by_cases hj : j < r0
    · simp only [hj, if_true]
      have hjn : j.toNat < r0.toNat := UInt64.lt_iff_toNat_lt.mp hj
      have hj1 : (j + 1).toNat = j.toNat + 1 := by
        rw [UInt64.toNat_add]; simp; omega
      obtain ⟨ids, e1, e2⟩ := v47_run hs hx n (j + 1) r0 _ h1 h2 (by omega)
      refine ⟨bget s (3 * g47 4294967296 s x j + 2) :: ids, by rw [e1]; simp [bpush], ?_⟩
      rw [accL_succ hjn]; rw [hj1] at e2
      exact .cons (arg_run hs hx (by omega) (by omega)) e2
    · simp only [hj, if_false]
      have : r0.toNat ≤ j.toNat := by have := (not_congr UInt64.lt_iff_toNat_lt).mp hj; omega
      refine ⟨[], by simp, ?_⟩
      have : r0.toNat - j.toNat = 0 := by omega
      simp only [accL, this, List.range'_zero, List.map_nil]; exact .nil

/-! ## One `app` build -/

variable {cp : UInt64} {NN : Nat}

theorem mkApp_ok {s ht : Buf} {na f a : UInt64} {F A : Expr} {R : Ar4} (hJ : AJ cp NN s ht na)
    (hf : ExIn nms lits s f.toNat F) (ha : ExIn nms lits s a.toNat A) (hr : m32 s ht na cp 11 f a = R)
    (hv : R.2.2.2 ≠ U) :
    AJ cp NN R.1 R.2.1 R.2.2.1 ∧ (∃ L, R.1 = s ++ L) ∧ ExIn nms lits R.1 R.2.2.2.toNat (.app F A) := by
  have hl := hJ.len.1
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ :=
    mk_ok hJ (by decide) ⟨fun _ => fit_lt hl hf, fun _ => fit_lt hl ha⟩ (by unfold PadT; simp) (by unfold SrtT; simp) hr hv
  refine ⟨hA', ⟨L, hL⟩, ?_⟩
  rw [hL] at w0 w1 w2 ⊢
  exact nbI_app (hL ▸ hA'.od) (hL ▸ hA'.len.1) hlt w0 w1 w2 (hf.mono L) (ha.mono L)

/-- `b47` rebuilds `mkAppN X (rst e j)` -/
theorem b47_run {x : UInt64} {e : Expr} :
    ∀ (n : Nat) (a : Ar4) (j : UInt64) (X : Expr) (s0 : Buf), (∃ L, a.1 = s0 ++ L) → ExIn nms lits s0 x.toNat e →
      AJ cp NN a.1 a.2.1 a.2.2.1 → ExIn nms lits a.1 a.2.2.2.toNat X → j.toNat ≤ e.getAppArgs.length →
      j.toNat < 4294967296 → (b47 n a cp x j).2.2.2 ≠ U →
      AJ cp NN (b47 n a cp x j).1 (b47 n a cp x j).2.1 (b47 n a cp x j).2.2.1 ∧
        (∃ L, (b47 n a cp x j).1 = a.1 ++ L) ∧
        ExIn nms lits (b47 n a cp x j).1 (b47 n a cp x j).2.2.2.toNat (Expr.mkAppN X (rst e j.toNat))
  | 0, ⟨s, ht, na, v⟩, j, X, s0, _, _, _, _, _, _, h => by simp [b47, U] at h
  | n + 1, ⟨s, ht, na, v⟩, j, X, s0, ⟨L0, hL0⟩, hx, hA, hX, hj, hj2, h => by
    simp only at hL0 hA hX
    simp only [b47] at h ⊢
    by_cases hU : v = U
    · subst hU; simp [U] at h
    simp only [show (v == 18446744073709551615) = false by simpa [U] using hU, Bool.false_eq_true, if_false] at h ⊢
    by_cases h0 : j = 0
    · subst h0; simp only [beq_self_eq_true, if_true, UInt64.toNat_zero, rst, Expr.mkAppN]; exact ⟨hA, ⟨[], by simp⟩, hX⟩
    simp only [show (j == 0) = false by simpa using h0, Bool.false_eq_true, if_false] at h ⊢
    have hj0 : j.toNat ≠ 0 := fun h' => h0 (UInt64.toNat_inj.mp (by simpa using h'))
    have hj1 : (j - 1).toNat = j.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]; · simp
      · rw [UInt64.le_iff_toNat_le]; simp; omega
    have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
    have hxs : ExIn nms lits s x.toNat e := by rw [hL0]; exact hx.mono L0
    have ha := arg_run hs hxs (j := j - 1) (by omega) (by omega)
    generalize hr : m32 s ht na cp 11 v (bget s (3 * g47 4294967296 s x (j - 1) + 2)) = R at h ⊢
    have hRv : R.2.2.2 ≠ U := by
      intro hR; obtain ⟨s', ht', na', v'⟩ := R; simp only at hR; subst hR; cases n <;> simp [b47, U] at h
    obtain ⟨hA', ⟨L, hL⟩, hR⟩ := mkApp_ok hA hX ha hr hRv
    rw [hj1] at hR
    obtain ⟨i1, ⟨L', hL'⟩, i3⟩ := b47_run n R (j - 1) _ s0 ⟨L0 ++ L, by rw [hL, hL0]; simp⟩ hx hA' hR (by omega) (by omega) h
    refine ⟨i1, ⟨L ++ L', by rw [hL', hL]; simp⟩, ?_⟩
    rw [hj1] at i3
    obtain ⟨k, hk⟩ : ∃ k, j.toNat = k + 1 := ⟨j.toNat - 1, by omega⟩
    rw [hk, rst_succ k e (by omega)]
    simpa [hk, Expr.mkAppN] using i3

end Depfree
