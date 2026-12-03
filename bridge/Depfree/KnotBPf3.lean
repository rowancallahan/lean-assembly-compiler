import Depfree.KnotBPj
import ConLeche.Verify.Cached.OpsC

/-! DEPFREE M3c pilot (B), part 3: `k48` refines con-leche's knot, by induction on nk's fuel.

`KC … op … m`: the op word and its parameters mean the con-leche computation `m` (the knot at level `l`, the loop
budgets `f`, the depth `d`). `k48_ok`: whenever nk answers, `m.run st` succeeds with the encoded value and the
states stay related (`Res`). -/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Depfree
open ConLeche Cached

abbrev LK (fe : FEnv) (l : UInt64) (ch : Bool) (d f : UInt64) : Expr → CheckCM Expr :=
  whnfCoreLoopI .verified (Kn fe l) fe ch d.toNat f.toNat



/-- the rest of `whnfStepI` after the `whnfCore` call (`k` = the whnf loop at budget `F`) -/
def WS (fe : FEnv) (l d : UInt64) (F : Nat) (e₁ : Expr) : CheckCM Expr := do
  match ← reduceNatI (Kn fe l) fe d.toNat e₁ with
  | some e₂ => whnfLoopI (Kn fe l) fe d.toNat F e₂
  | none =>
    match ← unfoldDefinitionI fe e₁ with
    | some e₂ => whnfLoopI (Kn fe l) fe d.toNat F e₂
    | none => pure e₁

/-- its delta part -/
def WU (fe : FEnv) (l d : UInt64) (F : Nat) (e₁ : Expr) : CheckCM Expr := do
  match ← unfoldDefinitionI fe e₁ with
  | some e₂ => whnfLoopI (Kn fe l) fe d.toNat F e₂
  | none => pure e₁

def nargs (e : Expr) : Nat := e.getAppArgs.length

section
variable (nms : List Name) (lits : List Literal) (fe : FEnv)

inductive KC (s : Buf) (v : UInt64) : UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → CheckCM Expr → Prop
  | wcore {ch : Bool} {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s x.toNat e →
      KC s v 0 (cw ch) l f d x y z w ((Kn fe l).whnfCore ch d.toNat e)
  | loop {ch : Bool} {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s v.toNat e →
      KC s v 1 (cw ch) l f d x y z w (LK fe l ch d f e)
  | app {ch : Bool} {l f d x y z w : UInt64} {ev ee : Expr} : ExIn nms lits s v.toNat ev → ExIn nms lits s x.toNat ee →
      y.toNat ≤ nargs ee → nargs ee < 4294967296 →
      KC s v 2 (cw ch) l f d x y z w (whnfAppI .verified (Kn fe l) fe d.toNat (LK fe l ch d f) ev (rst ee y.toNat))
  | peel {ch : Bool} {l f d x y z w : UInt64} {te ee : Expr} : ExIn nms lits s x.toNat te → ExIn nms lits s y.toNat ee →
      w.toNat ≤ z.toNat → z.toNat ≤ nargs ee → nargs ee < 4294967296 →
      KC s v 3 (cw ch) l f d x y z w
        (betaPeelI .verified (Kn fe l) fe d.toNat (LK fe l ch d f) te (accL ee z.toNat w.toNat) (rst ee w.toNat))
  | whnf {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s x.toNat e →
      KC s v 4 0 l f d x y z w ((Kn fe l).whnf d.toNat e)
  | wloop {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s v.toNat e →
      KC s v 5 0 l f d x y z w (whnfLoopI (Kn fe l) fe d.toNat f.toNat e)
  | wstep {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s v.toNat e → f ≠ 0 →
      KC s v 6 0 l f d x y z w (WS fe l d (f.toNat - 1) e)
  | wunf {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s v.toNat e → f ≠ 0 →
      KC s v 10 0 l f d x y z w (WU fe l d (f.toNat - 1) e)
  | infer {l f d x y z w : UInt64} {e : Expr} : ExIn nms lits s x.toNat e →
      KC s v 7 0 l f d x y z w ((Kn fe l).infer d.toNat e)
  | proj {ch : Bool} {l f d x y z w : UInt64} {k : Expr → CheckCM Expr} {sn : Name} {i : Nat} {pe c : Expr} :
      ExIn nms lits s x.toNat (.proj sn i pe) → ExIn nms lits s v.toNat c →
      KC s v 11 (cw ch) l f d x y z w (PJ fe l d k sn i (.proj sn i pe) c)
end

section
variable {nms : List Name} {lits : List Literal} {fe : FEnv} {cp : UInt64} {NN NM : Nat} {et cb : Buf}
  {vb : UInt64} {pt lk gw : Buf}

theorem k48_U (n : Nat) (op q l f d x y z w : UInt64) (mt s ht : Buf) (na : UInt64) :
    k48 n et cb vb pt lk gw cp op q l f d x y z w (mt, s, ht, na, U) = (mt, s, ht, na, U) := by
  cases n <;> simp [k48, U]

theorem res_U {a : T5} {st : CState} {m : CheckCM Expr} {mt s ht : Buf} {na : UInt64} :
    Res nms lits fe cp NN NM et cb vb pt lk gw a (mt, s, ht, na, 18446744073709551615) st m := fun h => absurd rfl h

/-- **one nested call** `k48 n OPK … (k48 n OP … a)`: compose the two claims through `>>=` -/
theorem nest {a b c : T5} {st : CState} {m1 : CheckCM Expr} {g : Expr → CheckCM Expr}
    (h1 : Res nms lits fe cp NN NM et cb vb pt lk gw a b st m1) (hc : b.2.2.2.2 = U → c.2.2.2.2 = U)
    (h2 : ∀ e1 st1, KR nms lits fe cp NN NM et cb vb pt lk gw b st1 → (∃ L, b.2.1 = a.2.1 ++ L) →
      ExIn nms lits b.2.1 b.2.2.2.2.toNat e1 → b.2.2.2.2 ≠ U → Res nms lits fe cp NN NM et cb vb pt lk gw b c st1 (g e1)) :
    Res nms lits fe cp NN NM et cb vb pt lk gw a c st (m1 >>= g) := by
  intro hcU
  have hb : b.2.2.2.2 ≠ U := fun h => hcU (hc h)
  obtain ⟨e1, st1, r1, k1, ⟨L1, p1⟩, x1⟩ := h1 hb
  obtain ⟨e2, st2, r2, k2, ⟨L2, p2⟩, x2⟩ := h2 e1 st1 k1 ⟨L1, p1⟩ x1 hb hcU
  exact ⟨e2, st2, by rw [run_bind r1]; exact r2, k2, ⟨L1 ++ L2, by rw [p2, p1]; simp⟩, x2⟩

/-- a value return -/
theorem res_ret {mt s ht : Buf} {na v : UInt64} {st : CState} {m : CheckCM Expr} {e : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hm : m.run st = .ok (e, st))
    (hx : ExIn nms lits s v.toNat e) {a : T5} (ha : a.2.1 = s) :
    Res nms lits fe cp NN NM et cb vb pt lk gw a (mt, s, ht, na, v) st m :=
  fun _ => ⟨e, st, hm, hK, ⟨[], by rw [ha]; simp⟩, hx⟩

/-- a node of the arena is not `U` -/
theorem node_ne_U {cp : UInt64} {NN : Nat} {s ht : Buf} {na x : UInt64} {e : Expr} (hA : AJ cp NN s ht na)
    (hx : ExIn nms lits s x.toNat e) : x ≠ U := by
  intro h; subst h; have := hx.2; have := hA.len; simp [U] at *; omega

theorem KR.setv {mt s ht : Buf} {na v v' : UInt64} {st : CState}
    (h : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v') st :=
  ⟨h.aj, h.env, h.tab, h.ic, h.cv, h.ct, h.pj, h.lkr, h.gr, h.gn, h.gs⟩

theorem ne_of_beq_false {a b : UInt64} (h : a ≠ b) : (a == b) = false := by simpa using h

theorem bU {v : UInt64} (h : v ≠ U) : (v == 18446744073709551615) = false := by simpa [U] using h

theorem bget_occ {mt : Buf} {j : UInt64} (h : 4 * j.toNat + 3 < 2 ^ 64) (ho : Occ mt j.toNat) :
    (bget mt (4 * j) == 0) = false := by
  simp only [bget, tn4 h]; simp only [Occ, wd] at ho; simpa using ho

theorem bget_nocc {mt : Buf} {j : UInt64} (h : 4 * j.toNat + 3 < 2 ^ 64) (ho : ¬ Occ mt j.toNat) :
    (bget mt (4 * j) == 0) = true := by
  simp only [bget, tn4 h]; simp only [Occ, wd, Decidable.not_not] at ho; simp only [List.getD_eq_getElem?_getD] at ho; simp [ho]

theorem bget_val {mt : Buf} {j : UInt64} (h : 4 * j.toNat + 3 < 2 ^ 64) : bget mt (4 * j + 3) = valAt mt j.toNat := by
  have := tn4a (i := j) (a := 3) (by omega) h
  simp only [bget, valAt, wd]; rw [show (4 * j + 3 : UInt64) = 4 * j + UInt64.ofNat 3 from rfl, this]

/-- **the memo insertion op** (8): it succeeds only at a miss, and then extends the table -/
theorem k48_memo (n : Nat) {κ x : UInt64} {mt s ht : Buf} {na v : UInt64} {M : K3 → Option UInt64}
    (hI : Inv (hc31 cp) mt NM M) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM) (hk : κ ≠ U)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 κ x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    M (κ, x, 0) = none ∧ ∃ mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 κ x 0 0 (mt, s, ht, na, v) = (mt', s, ht, na, v) ∧
      Inv (hc31 cp) mt' NM (upd M (κ, x, 0) v) := by
  cases n with
  | zero => simp [k48, U] at hR
  | succ n =>
    by_cases hv : v = U
    · subst hv; rw [k48_U] at hR; exact absurd rfl hR
    simp only [k48, bU hv, Bool.false_eq_true, if_false, show ((8 : UInt64) == 0) = false from rfl,
      show ((8 : UInt64) == 1) = false from rfl, show ((8 : UInt64) == 2) = false from rfl,
      show ((8 : UInt64) == 3) = false from rfl, show ((8 : UInt64) == 4) = false from rfl,
      show ((8 : UInt64) == 5) = false from rfl, show ((8 : UInt64) == 6) = false from rfl,
      show ((8 : UInt64) == 10) = false from rfl, show ((8 : UInt64) == 7) = false from rfl,
      show ((8 : UInt64) == 8) = true from rfl, if_true] at hR ⊢
    have hf := y31_find hI hN hc0 hcN 4294967296 κ x 0
    generalize y31 4294967296 mt κ x 0 (h31 cp κ x 0) = j at hR hf ⊢
    rcases hf with hj | ⟨hjN, hrun, (⟨hocc, _⟩ | ⟨hnocc, hnone⟩)⟩
    · subst hj; simp [U] at hR
    · have h4 : 4 * j.toNat + 3 < 2 ^ 64 := by omega
      have hjU : (j == 18446744073709551615) = false := by
        apply ne_of_beq_false; intro e; subst e; simp at hjN; omega
      simp only [hjU, bget_occ h4 hocc, Bool.false_eq_true, if_false] at hR
      simp [U] at hR
    · have h4 : 4 * j.toNat + 3 < 2 ^ 64 := by omega
      have hjU : (j == 18446744073709551615) = false := by
        apply ne_of_beq_false; intro e; subst e; simp at hjN; omega
      simp only [hjU, bget_nocc h4 hnocc, Bool.false_eq_true, if_false, if_true]
      exact ⟨hnone, _, rfl, w31_inv hI hN hk hjN hrun hnocc⟩

/-- table, then the three memo relations, after an insertion at `(κ, x, 0)` -/
theorem memo_core (n : Nat) (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM)
    {κ x : UInt64} (hk : κ ≠ U) {mt s ht : Buf} {na v : UInt64} {st : CState}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 κ x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    ∃ M mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 κ x 0 0 (mt, s, ht, na, v) = (mt', s, ht, na, v) ∧ M (κ, x, 0) = none ∧
      Inv (hc31 cp) mt' NM (upd M (κ, x, 0) v) ∧ MRel nms lits 0 M s st.whnfCoreC ∧ MRel nms lits 1 M s st.whnfC ∧
      MRel nms lits 2 M s st.inferC ∧ MRel nms lits 3 M s st.whnfCoreCheapC := by
  obtain ⟨M, hI, m0, m1, m2, m3⟩ := hK.tab
  obtain ⟨hn, mt', he, hI'⟩ := k48_memo n hI hN hc0 hcN hk hR
  exact ⟨M, mt', he, hn, hI', m0, m1, m2, m3⟩

theorem memo_res0 (n : Nat) (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM)
    {x : UInt64} {mt s ht : Buf} {na v : UInt64} {st : CState} {e r : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hx : ExIn nms lits s x.toNat e)
    (hv : ExIn nms lits s v.toNat r)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 0 x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    st.whnfCoreC[e]? = none ∧ ∃ mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 0 x 0 0 (mt, s, ht, na, v) = (mt', s, ht, na, v) ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw (mt', s, ht, na, v) { st with whnfCoreC := st.whnfCoreC.insert e r } := by
  obtain ⟨M, mt', he, hn, hI', m0, m1, m2, m3⟩ := memo_core n hG hN hc0 hcN (by simp [U]) hK hR
  have hA := hK.aj
  refine ⟨m0.miss hG hA hx hn, mt', he, hA, hK.env, ⟨_, hI', m0.ins hG hA hx hv hn, m1.other (by decide) _ _,
    m2.other (by decide) _ _, m3.other (by decide) _ _⟩, hK.ic, hK.cv, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩

theorem memo_res1 (n : Nat) (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM)
    {x : UInt64} {mt s ht : Buf} {na v : UInt64} {st : CState} {e r : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hx : ExIn nms lits s x.toNat e)
    (hv : ExIn nms lits s v.toNat r)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 1 x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    st.whnfC[e]? = none ∧ ∃ mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 1 x 0 0 (mt, s, ht, na, v) = (mt', s, ht, na, v) ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw (mt', s, ht, na, v) { st with whnfC := st.whnfC.insert e r } := by
  obtain ⟨M, mt', he, hn, hI', m0, m1, m2, m3⟩ := memo_core n hG hN hc0 hcN (by simp [U]) hK hR
  have hA := hK.aj
  refine ⟨m1.miss hG hA hx hn, mt', he, hA, hK.env, ⟨_, hI', m0.other (by decide) _ _, m1.ins hG hA hx hv hn,
    m2.other (by decide) _ _, m3.other (by decide) _ _⟩, hK.ic, hK.cv, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩

theorem memo_res2 (n : Nat) (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM)
    {x : UInt64} {mt s ht : Buf} {na v : UInt64} {st : CState} {e r : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hx : ExIn nms lits s x.toNat e)
    (hv : ExIn nms lits s v.toNat r)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 2 x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    st.inferC[e]? = none ∧ ∃ mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 2 x 0 0 (mt, s, ht, na, v) = (mt', s, ht, na, v) ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw (mt', s, ht, na, v) { st with inferC := st.inferC.insert e r } := by
  obtain ⟨M, mt', he, hn, hI', m0, m1, m2, m3⟩ := memo_core n hG hN hc0 hcN (by simp [U]) hK hR
  have hA := hK.aj
  refine ⟨m2.miss hG hA hx hn, mt', he, hA, hK.env, ⟨_, hI', m0.other (by decide) _ _, m1.other (by decide) _ _,
    m2.ins hG hA hx hv hn, m3.other (by decide) _ _⟩, hK.ic, hK.cv, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩

theorem memo_res3 (n : Nat) (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM)
    {x : UInt64} {mt s ht : Buf} {na v : UInt64} {st : CState} {e r : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hx : ExIn nms lits s x.toNat e)
    (hv : ExIn nms lits s v.toNat r)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 3 x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    st.whnfCoreCheapC[e]? = none ∧ ∃ mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 3 x 0 0 (mt, s, ht, na, v) = (mt', s, ht, na, v) ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw (mt', s, ht, na, v) { st with whnfCoreCheapC := st.whnfCoreCheapC.insert e r } := by
  obtain ⟨M, mt', he, hn, hI', m0, m1, m2, m3⟩ := memo_core n hG hN hc0 hcN (by simp [U]) hK hR
  have hA := hK.aj
  refine ⟨m3.miss hG hA hx hn, mt', he, hA, hK.env, ⟨_, hI', m0.other (by decide) _ _, m1.other (by decide) _ _,
    m2.other (by decide) _ _, m3.ins hG hA hx hv hn⟩, hK.ic, hK.cv, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩

/-- the two `whnfCore` memos, selected by the `cheap` flag -/
def gW : Bool → CState → Std.HashMap Expr Expr
  | true, st => st.whnfCoreCheapC
  | false, st => st.whnfCoreC

def sW : Bool → CState → Std.HashMap Expr Expr → CState
  | true, st, mp => { st with whnfCoreCheapC := mp }
  | false, st, mp => { st with whnfCoreC := mp }

theorem sW_sW (ch : Bool) (st : CState) (a b : Std.HashMap Expr Expr) : sW ch (sW ch st a) b = sW ch st b := by
  cases ch <;> rfl

theorem wc_memo {fe : FEnv} {l : UInt64} {L d : Nat} {e : Expr} (ch : Bool) (hL : l.toNat = L + 1) :
    (Kn fe l).whnfCore ch d e = memoEI (gW ch) (sW ch)
      (fun d e => whnfCoreBodyI .verified (coreKnotI .verified fe L) fe ch d e) d e := by
  cases ch <;> (simp only [Kn, hL]; rfl)

theorem mrel_W {ch : Bool} {M : K3 → Option UInt64} {s : Buf} {st : CState}
    (m0 : MRel nms lits 0 M s st.whnfCoreC) (m3 : MRel nms lits 3 M s st.whnfCoreCheapC) :
    MRel nms lits (3 * cw ch) M s (gW ch st) := by
  cases ch
  · exact m0
  · exact m3

theorem memo_resW (n : Nat) (ch : Bool) (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat)
    (hcN : cp.toNat ≤ NM) {x : UInt64} {mt s ht : Buf} {na v : UInt64} {st : CState} {e r : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hx : ExIn nms lits s x.toNat e)
    (hv : ExIn nms lits s v.toNat r)
    (hR : (k48 n et cb vb pt lk gw cp 8 0 0 0 0 (3 * cw ch) x 0 0 (mt, s, ht, na, v)).2.2.2.2 ≠ U) :
    (gW ch st)[e]? = none ∧ ∃ mt', k48 n et cb vb pt lk gw cp 8 0 0 0 0 (3 * cw ch) x 0 0 (mt, s, ht, na, v) =
      (mt', s, ht, na, v) ∧ KR nms lits fe cp NN NM et cb vb pt lk gw (mt', s, ht, na, v) (sW ch st ((gW ch st).insert e r)) := by
  cases ch
  · exact memo_res0 n hG hN hc0 hcN hK hx hv hR
  · exact memo_res3 n hG hN hc0 hcN hK hx hv hR

/-- the memo lookup of ops 0/4/7: `U`, a hit (`M` has the value), or a miss -/
theorem look48 (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM) {M : K3 → Option UInt64} {mt : Buf}
    (hI : Inv (hc31 cp) mt NM M) (κ x : UInt64) {j : UInt64} (hj : y31 4294967296 mt κ x 0 (h31 cp κ x 0) = j) :
    j = 18446744073709551615 ∨
      ((j == 18446744073709551615) = false ∧ (bget mt (4 * j) == 0) = false ∧ M (κ, x, 0) = some (bget mt (4 * j + 3))) ∨
      ((j == 18446744073709551615) = false ∧ (bget mt (4 * j) == 0) = true ∧ M (κ, x, 0) = none) := by
  have hf := y31_find hI hN hc0 hcN 4294967296 κ x 0
  simp only [hj] at hf
  rcases hf with hj | ⟨hjN, hrun, (⟨hocc, hv⟩ | ⟨hnocc, hnone⟩)⟩
  · exact .inl hj
  · have h4 : 4 * j.toNat + 3 < 2 ^ 64 := by omega
    have hjU : (j == 18446744073709551615) = false := by
      apply ne_of_beq_false; intro e; rw [e] at hjN; simp at hjN; omega
    exact .inr (.inl ⟨hjU, bget_occ h4 hocc, by rw [bget_val h4]; exact hv⟩)
  · have h4 : 4 * j.toNat + 3 < 2 ^ 64 := by omega
    have hjU : (j == 18446744073709551615) = false := by
      apply ne_of_beq_false; intro e; rw [e] at hjN; simp at hjN; omega
    exact .inr (.inr ⟨hjU, bget_nocc h4 hnocc, hnone⟩)

theorem lvl_pred {l : UInt64} (h : l ≠ 0) : ∃ L, l.toNat = L + 1 ∧ (l - 1).toNat = L := by
  have : l.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
  refine ⟨l.toNat - 1, by omega, ?_⟩
  rw [UInt64.toNat_sub_of_le]; · simp
  · rw [UInt64.le_iff_toNat_le]; simp; omega

theorem fuel62 : (4611686018427387904 : UInt64).toNat = whnfCoreLoopFuel := by unfold whnfCoreLoopFuel; rfl
theorem fuel62' : (4611686018427387904 : UInt64).toNat = whnfLoopFuel := by unfold whnfLoopFuel; rfl

theorem bZ {l : UInt64} (h : l ≠ 0) : (l == 0) = false := by simpa using h

theorem argsAcc : ∀ (e : Expr) (acc : List Expr), Expr.getAppArgsAccC e acc = e.getAppArgs ++ acc
  | .app f a, acc => by
    rw [show Expr.getAppArgsAccC (.app f a) acc = Expr.getAppArgsAccC f (a :: acc) from rfl, argsAcc f]
    simp [Expr.getAppArgs]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lam _ _ _, _ | .forallE _ _ _, _ | .letE _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => by simp [Expr.getAppArgsAccC, Expr.getAppArgs]

theorem argsC (e : Expr) : Expr.getAppArgsC e = e.getAppArgs := by simp [Expr.getAppArgsC, argsAcc]

/-- `nest` for an outer `k48` call on the inner call's tuple -/
theorem nest48 {n : Nat} {op q l f d x y z w : UInt64} {a b : T5} {st : CState} {m1 : CheckCM Expr}
    {g : Expr → CheckCM Expr} (h1 : Res nms lits fe cp NN NM et cb vb pt lk gw a b st m1)
    (h2 : ∀ e1 st1 mt1 s1 ht1 na1 v1, b = (mt1, s1, ht1, na1, v1) → KR nms lits fe cp NN NM et cb vb pt lk gw b st1 →
      (∃ L, s1 = a.2.1 ++ L) → ExIn nms lits s1 v1.toNat e1 → v1 ≠ U →
      Res nms lits fe cp NN NM et cb vb pt lk gw b (k48 n et cb vb pt lk gw cp op q l f d x y z w b) st1 (g e1)) :
    Res nms lits fe cp NN NM et cb vb pt lk gw a (k48 n et cb vb pt lk gw cp op q l f d x y z w b) st (m1 >>= g) := by
  obtain ⟨mt1, s1, ht1, na1, v1⟩ := b
  refine nest h1 (fun h => by simp only at h; subst h; rw [k48_U]) ?_
  intro e1 st1 hK hL hx hv
  exact h2 e1 st1 mt1 s1 ht1 na1 v1 rfl hK hL hx hv

theorem s64 {cp : UInt64} {NN : Nat} {s ht : Buf} {na : UInt64} (hA : AJ cp NN s ht na) : s.length < 2 ^ 64 := by
  have := hA.len'; omega

theorem lam_child {s : Buf} {x : UInt64} {ty b : Expr} {mb : BinderMeta} (hx : ExIn nms lits s x.toNat (.lam ty b mb))
    (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * bget s (3 * x + 2) + 1)).toNat b ∧
      PwAt nms s (bget s (3 * bget s (3 * x + 2) + 2)).toNat mb.pw := by
  obtain ⟨d1, d2, dp⟩ := hx.1.lam_inv
  have hlt : w s (3 * x.toNat + 2) < x.toNat := by cases hx.1; assumption
  have hlt2 : w s (3 * w s (3 * x.toNat + 2) + 1) < w s (3 * x.toNat + 2) := by cases hx.1; assumption
  have r := rdh hx.2 hs hlt
  rw [r.1, r.2]
  exact ⟨⟨d2, by have := hx.2; omega⟩, dp⟩

theorem proj_child {s : Buf} {x : UInt64} {sn : Name} {i : Nat} {pe : Expr}
    (hx : ExIn nms lits s x.toNat (.proj sn i pe)) (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat pe := by
  have r := (rdx hx.2 hs).2.1
  rw [r]
  obtain ⟨h1, h2⟩ := hx
  cases h1 with
  | proj _ hlt _ _ _ hc => exact ⟨hc, by omega⟩

theorem pw_never {s : Buf} {k : UInt64} {pw : PropWhen} (h : PwAt nms s k.toNat pw) (hs : s.length < 2 ^ 64)
    (hk : 3 * k.toNat + 3 ≤ s.length) (h20 : bget s (3 * k) = 20) : pw = .never := by
  have r := (rdx hk hs).1
  rw [h20] at r
  rcases h with ⟨_, rfl⟩ | ⟨ns, hn, rfl⟩
  · rfl
  · cases hn <;> simp at r <;> omega

theorem skip_never : CheckMode.betaSkip .verified PropWhen.never = true := by
  simp [CheckMode.betaSkip, CheckMode.certs, CheckMode.betaGate]

theorem KR.grow {mt s ht s' ht' : Buf} {na na' v v' : UInt64} {st : CState} {L : Buf}
    (h : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hA : AJ cp NN s' ht' na') (hL : s' = s ++ L) :
    KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s', ht', na', v') st := by
  subst hL
  obtain ⟨M, hI, m0, m1, m2, m3⟩ := h.tab
  exact ⟨hA, h.env.mono L, ⟨M, hI, m0.mono L, m1.mono L, m2.mono L, m3.mono L⟩, h.ic, h.cv, h.ct, h.pj.mono L, h.lkr, h.gr, h.gn, h.gs⟩

theorem res_pre {a b c : T5} {st : CState} {m : CheckCM Expr} {L : Buf} (h : Res nms lits fe cp NN NM et cb vb pt lk gw b c st m)
    (hL : b.2.1 = a.2.1 ++ L) : Res nms lits fe cp NN NM et cb vb pt lk gw a c st m := by
  intro hc
  obtain ⟨e', st', r, k, ⟨L', p⟩, x⟩ := h hc
  exact ⟨e', st', r, k, ⟨L ++ L', by rw [p, hL]; simp⟩, x⟩

theorem iota_false {fe : FEnv} {ev a : Expr}
    (h : ∀ c us, ev.getAppFn = .const c us → ∀ cv mI rP rules, fe.find? c ≠ some (.recInfo cv mI rP rules)) :
    iotaArityOk fe (.app ev a) = false := by
  unfold iotaArityOk
  simp only [Expr.getAppFn]
  split
  · rename_i c us hc
    split
    · rename_i cv mI rP rules hf; exact absurd hf (h c us hc cv mI rP rules)
    · rfl
  · rfl

theorem instC_self {e : Expr} {vs : List Expr} {d : Nat} (h : e.bvarB ≤ d) : Expr.instantiateListC e vs d = e := by
  unfold Expr.instantiateListC; split
  · rfl
  · simp [h]

/-- `instListM` returns `instantiateList` (its memo entries are correct), touching only `instC` -/
theorem instL_ok {a : T5} {st : CState} {e : Expr} {vs : List Expr} (hK : KR nms lits fe cp NN NM et cb vb pt lk gw a st) :
    ∃ st', (instListM e vs 0).run st = .ok (e.instantiateList vs 0, st') ∧ KR nms lits fe cp NN NM et cb vb pt lk gw a st' := by
  rw [← Expr.instantiateListC_spec]
  have hic := hK.ic
  have fin : ∀ X : Std.HashMap (Expr × List Expr × Nat) Expr,
      (∀ e vs d r, X[(e, vs, d)]? = some r → r = Expr.instantiateListC e vs d) →
      KR nms lits fe cp NN NM et cb vb pt lk gw a { st with instC := X } :=
    fun X hX => ⟨hK.aj, hK.env, hK.tab, hX, hK.cv, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩
  simp only [instListM, StateT.run, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure]
  split
  · rename_i hb; exact ⟨st, by rw [instC_self hb], hK⟩
  · split
    · rename_i r hr; exact ⟨st, by rw [hic _ _ _ _ hr], hK⟩
    · refine ⟨_, rfl, fin _ ?_⟩
      intro e' vs' d' r' h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i heq; simp at h'; simp only [beq_iff_eq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq; exact h'.symm
      · split at h'
        · exact hic _ _ _ _ h'
        · simp at h'

theorem vrel_of {s ids : Buf} {es : List Expr} (h : ExL nms lits s ids es) : VRelX nms lits ids es s :=
  ⟨h.len, h.get⟩

/-- the batched β substitution of PEEL: `x34`'s `instantiateList` against `instListM` -/
theorem pinst {mt s ht : Buf} {na v x y z w : UInt64} {st : CState} {te ee : Expr}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st) (hx : ExIn nms lits s x.toNat te)
    (hy : ExIn nms lits s y.toNat ee) (hwz : w.toNat ≤ z.toNat) (hz : z.toNat ≤ nargs ee) (hn : nargs ee < 4294967296)
    {R : Ar4} (hR : x34 (v47 4294967296 s y w z bnew) s ht na cp 5 0 (z - w) x 0 = R) (hRv : R.2.2.2 ≠ U) :
    ∃ st' L, (instListM te (accL ee z.toNat w.toNat) 0).run st = .ok (te.instantiateList (accL ee z.toNat w.toNat) 0, st') ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw (mt, R.1, R.2.1, R.2.2.1, R.2.2.2) st' ∧ R.1 = s ++ L ∧
      ExIn nms lits R.1 R.2.2.2.toNat (te.instantiateList (accL ee z.toNat w.toNat) 0) := by
  have hA := hK.aj
  have hs := s64 hA
  obtain ⟨ids, hids, hL⟩ := v47_run hs hy 4294967296 w z bnew (by simp [nargs] at hz; omega) (by omega) (by omega)
  simp only [bnew, List.nil_append] at hids
  simp only [bnew] at hR
  rw [hids] at hR
  have hlen : (accL ee z.toNat w.toNat).length = z.toNat - w.toNat := by simp [accL]
  have hzw : (z - w).toNat = z.toNat - w.toNat := by
    rw [UInt64.toNat_sub_of_le]; rw [UInt64.le_iff_toNat_le]; exact hwz
  obtain ⟨L, h1, h2, h3⟩ := x34_instList hA (vrel_of hL) (by rw [hzw, hlen]; exact Nat.le_refl _) hx hR hRv
  rw [hzw, ← hlen, List.take_length] at h3
  obtain ⟨st', r1, k1⟩ := instL_ok (e := te) (vs := accL ee z.toNat w.toNat) hK
  exact ⟨st', L, r1, k1.grow h2 h1, h1, by simpa using h3⟩

/-- `reduceNatI` does nothing unless the head is a level-free constant applied to one or two arguments -/
theorem rn_none {r : CoreFnsI} {d : Nat} {st : CState} {e : Expr}
    (h1 : ∀ c b, e ≠ .app (.const c []) b) (h2 : ∀ c a b, e ≠ .app (.app (.const c []) a) b) :
    (reduceNatI r fe d e).run st = .ok (none, st) := by
  unfold reduceNatI
  cases e with
  | app f1 b =>
    cases f1 with
    | const c us => cases us with
      | nil => exact absurd rfl (h1 c b)
      | cons u us => rfl
    | app f2 a => cases f2 with
      | const c us => cases us with
        | nil => exact absurd rfl (h2 c a b)
        | cons u us => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem const_levels {s : Buf} {x : UInt64} {c : Name} {us : List Level} (hx : ExIn nms lits s x.toNat (.const c us))
    (hs : s.length < 2 ^ 64) (h9 : ¬ bget s (3 * bget s (3 * x + 2)) = 9) : us ≠ [] := by
  rintro rfl
  have r := rdx hx.2 hs
  have hl : LsAt nms s (Depfree.w s (3 * x.toNat + 2)) [] ∧ Depfree.w s (3 * x.toNat + 2) < x.toNat := by
    cases hx.1; exact ⟨‹_›, ‹_›⟩
  have h0 : Depfree.w s (3 * Depfree.w s (3 * x.toNat + 2)) = 9 := by cases hl.1; assumption
  have hk : 3 * (bget s (3 * x + 2)).toNat + 3 ≤ s.length := by rw [r.2.2]; have := hx.2; omega
  apply h9; rw [← r.2.2] at h0; exact toU ((rdx hk hs).1.trans h0) (by decide)

theorem b47_U (n : Nat) (s ht : Buf) (na c x j : UInt64) : b47 n (s, ht, na, U) c x j = (s, ht, na, U) := by
  cases n <;> simp [b47, U]

/-- `constValAtM` returns the instantiated value (its memo entries are correct), touching only `constValAt` -/
theorem cval_ok {a : T5} {st : CState} {c : Name} {us : List Level} {cv : ConstantVal} {val : Expr}
    {hh : ReducibilityHint} (hK : KR nms lits fe cp NN NM et cb vb pt lk gw a st) (hf : fe.find? c = some (.defnInfo cv val hh)) :
    ∃ st', (constValAtM fe c c us).run st = .ok (Expr.instLevelParams cv.levelParams us val, st') ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw a st' := by
  have hcv := hK.cv
  simp only [constValAtM, StateT.run_bind]
  have e1 : (modifyGet (fun s : CState => (s.constValAt[(c, us)]?, s)) : CheckCM _).run st =
      .ok (st.constValAt[(c, us)]?, st) := rfl
  rw [e1]
  cases hhit : st.constValAt[(c, us)]? with
  | some i =>
    obtain ⟨cv', v', h', hf', hi⟩ := hcv c us i hhit
    rw [hf] at hf'; cases hf'
    refine ⟨st, ?_, hK⟩
    simp only [hhit, hi]; rfl
  | none =>
    refine ⟨{ st with constValAt := st.constValAt.insert (c, us) (Expr.instLevelParams cv.levelParams us val) }, ?_,
      ⟨hK.aj, hK.env, hK.tab, hK.ic, ?_, hK.ct, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩⟩
    · simp only [hhit, hf]; rfl
    · intro n' us' i h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i heq; simp only [beq_iff_eq, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        simp at h'; exact ⟨cv, val, hh, hf, h'.symm⟩
      · exact hcv n' us' i h'

theorem unf_none {st : CState} {e : Expr} (h : ∀ c us, e.getAppFn = .const c us →
    ∀ cv v hh, fe.find? c = some (.defnInfo cv v hh) → us.length ≠ cv.levelParams.length) :
    (unfoldDefinitionI fe e).run st = .ok (none, st) := by
  unfold unfoldDefinitionI
  split
  · rename_i c us hc
    simp only [pure_bind]
    split
    · rename_i cv v hh' hf
      rw [if_neg (h c us hc cv v hh' hf)]; rfl
    · rfl
  · rfl

theorem unf_some {st st' : CState} {e : Expr} {c : Name} {us : List Level} {cv : ConstantVal} {val : Expr}
    {hh : ReducibilityHint} (hfn : e.getAppFn = .const c us) (hf : fe.find? c = some (.defnInfo cv val hh))
    (hl : us.length = cv.levelParams.length)
    (hc : (constValAtM fe c c us).run st = .ok (Expr.instLevelParams cv.levelParams us val, st')) :
    (unfoldDefinitionI fe e).run st =
      .ok (some (Expr.mkAppN (Expr.instLevelParams cv.levelParams us val) e.getAppArgs), st') := by
  unfold unfoldDefinitionI
  rw [hfn]
  simp only [pure_bind, hf, hl, if_true]
  rw [run_bind hc]
  simp only [mkAppNM, pure_bind, argsC]; rfl

theorem mkSucc_ok {s ht : Buf} {na u : UInt64} {l : Level} {R : Ar4} (hJ : AJ cp NN s ht na)
    (hu : LvIn nms s u.toNat l) (hr : m32 s ht na cp 1 u 0 = R) (hv : R.2.2.2 ≠ U) :
    AJ cp NN R.1 R.2.1 R.2.2.1 ∧ (∃ L, R.1 = s ++ L) ∧ LvIn nms R.1 R.2.2.2.toNat (.succ l) := by
  have hl := hJ.len.1
  have hun : u.toNat < na.toNat := by have := hu.2; omega
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ :=
    mk_ok hJ (by decide) ⟨fun _ => hun, fun h => by unfold Pp2 at h; simp at h⟩ (by unfold PadT; simp) (by unfold SrtT; simp) hr hv
  refine ⟨hA', ⟨L, hL⟩, ?_⟩
  have o := (hA'.od _ hlt).1 (by rw [w0]; unfold Pp1; simp)
  have hl' := hA'.len.1
  refine ⟨.succ (by rw [w0]; rfl) o (by rw [w1, hL]; exact (hu.mono L).1), by omega⟩

theorem mkSort_ok {s ht : Buf} {na u : UInt64} {l : Level} {R : Ar4} (hJ : AJ cp NN s ht na)
    (hu : LvIn nms s u.toNat l) (hr : m32 s ht na cp 7 u 0 = R) (hv : R.2.2.2 ≠ U) :
    AJ cp NN R.1 R.2.1 R.2.2.1 ∧ (∃ L, R.1 = s ++ L) ∧ ExIn nms lits R.1 R.2.2.2.toNat (.sort l) := by
  have hl := hJ.len.1
  have hun : u.toNat < na.toNat := by have := hu.2; omega
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ :=
    mk_ok hJ (by decide) ⟨fun _ => hun, fun h => by unfold Pp2 at h; simp at h⟩ (by unfold PadT; simp) (by unfold SrtT; simp) hr hv
  refine ⟨hA', ⟨L, hL⟩, ?_⟩
  have o := (hA'.od _ hlt).1 (by rw [w0]; unfold Pp1; simp)
  have hl' := hA'.len.1
  refine ⟨.sort (by rw [w0]; rfl) o (by rw [w1, hL]; exact (hu.mono L).1), by omega⟩

theorem mkNil_ok {s ht : Buf} {na : UInt64} {R : Ar4} (hJ : AJ cp NN s ht na)
    (hr : m32 s ht na cp 9 0 0 = R) (hv : R.2.2.2 ≠ U) :
    AJ cp NN R.1 R.2.1 R.2.2.1 ∧ (∃ L, R.1 = s ++ L) ∧ LsAt nms R.1 R.2.2.2.toNat [] ∧
      3 * R.2.2.2.toNat + 3 ≤ R.1.length := by
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ :=
    mk_ok hJ (by decide) ⟨fun h => by unfold Pp1 at h; simp at h, fun h => by unfold Pp2 at h; simp at h⟩
      (by unfold PadT; simp) (by unfold SrtT; simp) hr hv
  have hl' := hA'.len.1
  exact ⟨hA', ⟨L, hL⟩, .nil (by rw [w0]; rfl), by omega⟩

theorem mkConst0_ok {s ht : Buf} {na ni u : UInt64} {N : Name} {R : Ar4} (hJ : AJ cp NN s ht na)
    (hn : nms[ni.toNat]? = some N) (hu : LsAt nms s u.toNat []) (hub : 3 * u.toNat + 3 ≤ s.length)
    (hr : m32 s ht na cp 8 ni u = R) (hv : R.2.2.2 ≠ U) :
    AJ cp NN R.1 R.2.1 R.2.2.1 ∧ (∃ L, R.1 = s ++ L) ∧ ExIn nms lits R.1 R.2.2.2.toNat (.const N []) := by
  have hl := hJ.len.1
  have hun : u.toNat < na.toNat := by omega
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ :=
    mk_ok hJ (by decide) ⟨fun h => by unfold Pp1 at h; simp at h, fun _ => hun⟩
      (by unfold PadT; simp) (by unfold SrtT; simp) hr hv
  refine ⟨hA', ⟨L, hL⟩, ?_⟩
  have o := (hA'.od _ hlt).2 (by rw [w0]; unfold Pp2; simp)
  have hl' := hA'.len.1
  refine ⟨.const (by rw [w0]; rfl) (by rw [w1]; exact hn) o (by rw [w2, hL]; exact hu.mono L hub), by omega⟩

theorem k48_9 (n : Nat) {mt s ht : Buf} {na v : UInt64} (hv : v ≠ U) :
    k48 (n + 1) et cb vb pt lk gw cp 9 0 0 0 0 0 0 0 0 (mt, s, ht, na, v) = (mt, m32 s ht na cp 7 v 0) := by
  simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]

/-- `constTyAtM` returns the instantiated type (its memo entries are correct), touching only `constTyAt` -/
theorem ctyp_ok {a : T5} {st : CState} {c : Name} {us : List Level} {ci : ConstantInfo}
    (hK : KR nms lits fe cp NN NM et cb vb pt lk gw a st) (hf : fe.find? c = some ci) :
    ∃ st', (constTyAtM fe c c us).run st =
      .ok (Expr.instLevelParams ci.toConstantVal.levelParams us ci.toConstantVal.type, st') ∧
      KR nms lits fe cp NN NM et cb vb pt lk gw a st' := by
  have hct := hK.ct
  simp only [constTyAtM, StateT.run_bind]
  have e1 : (modifyGet (fun s : CState => (s.constTyAt[(c, us)]?, s)) : CheckCM _).run st =
      .ok (st.constTyAt[(c, us)]?, st) := rfl
  rw [e1]
  cases hhit : st.constTyAt[(c, us)]? with
  | some i =>
    obtain ⟨ci', hf', hi⟩ := hct c us i hhit
    rw [hf] at hf'; cases hf'
    refine ⟨st, ?_, hK⟩
    simp only [hhit, hi]; rfl
  | none =>
    refine ⟨{ st with constTyAt :=
        st.constTyAt.insert (c, us) (Expr.instLevelParams ci.toConstantVal.levelParams us ci.toConstantVal.type) }, ?_,
      ⟨hK.aj, hK.env, hK.tab, hK.ic, hK.cv, ?_, hK.pj, hK.lkr, hK.gr, hK.gn, hK.gs⟩⟩
    · simp only [hhit, hf]; rfl
    · intro n' us' i h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · rename_i heq; simp only [beq_iff_eq, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        simp at h'; exact ⟨ci, hf, h'.symm⟩
      · exact hct n' us' i h'

theorem infer_const {r : CoreFnsI} {d : Nat} {c : Name} {us : List Level} {ci : ConstantInfo}
    (hf : fe.find? c = some ci) (ht : ci.isTowerEntry = false) (hl : us.length = ci.toConstantVal.levelParams.length) :
    inferBodyI .verified r fe d (.const c us) = constTyAtM fe c c us := by
  simp [inferBodyI, hf, ht, hl]

/-! ## The main theorem -/

theorem k48_ok (hG : Glob nms lits) (hN : 4 * NM + 3 < 2 ^ 64) (hc0 : 0 < cp.toNat) (hcN : cp.toNat ≤ NM) :
    ∀ (n : Nat) (op q l f d x y z w : UInt64) (mt s ht : Buf) (na v : UInt64) (st : CState) (m : CheckCM Expr),
      KC nms lits fe s v op q l f d x y z w m → KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) st → v ≠ U →
      Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) (k48 n et cb vb pt lk gw cp op q l f d x y z w (mt, s, ht, na, v)) st m := by
  intro n
  induction n with
  | zero =>
    intro op q l f d x y z w mt s ht na v st m hC hK hv
    simp only [k48]; exact res_U
  | succ n ih =>
    intro op q l f d x y z w mt s ht na v st m hC hK hv
    have hA := hK.aj
    cases hC with
    | @wcore ch _ _ _ _ _ _ _ e hx =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      by_cases hl : l = 0
      · subst hl; simp; exact res_U
      obtain ⟨L, hL, hL1⟩ := lvl_pred hl
      simp only [bZ hl, Bool.false_eq_true, if_false]
      obtain ⟨M, hI, m0, m1, m2, m3⟩ := hK.tab
      have mW := mrel_W (ch := ch) m0 m3
      generalize hj : y31 4294967296 mt (3 * cw ch) x 0 (h31 cp (3 * cw ch) x 0) = j
      have hlk := look48 hN hc0 hcN hI (3 * cw ch) x hj
      have hK0 := wc_memo (fe := fe) (d := d.toNat) (e := e) ch hL
      rcases hlk with rfl | ⟨hjU, hb, hm⟩ | ⟨hjU, hb, hm⟩
      · simp; exact res_U
      · simp only [hjU, hb, Bool.false_eq_true, if_false]
        obtain ⟨r, hr, hrx⟩ := mW.hit hG hA hx hm
        exact res_ret hK.setv (by rw [hK0]; exact memoEI_hit hr) hrx rfl
      · simp only [hjU, hb, Bool.false_eq_true, if_false, if_true]
        have hxU := node_ne_U hA hx
        have h1 := ih 1 (cw ch) (l - 1) 4611686018427387904 d 0 0 0 0 mt s ht na x st _ (.loop hx) hK.setv hxU
        generalize k48 n et cb vb pt lk gw cp 1 (cw ch) (l - 1) 4611686018427387904 d 0 0 0 0 (mt, s, ht, na, x) = b at h1 ⊢
        obtain ⟨mt1, s1, ht1, na1, v1⟩ := b
        intro hR
        have hv1 : v1 ≠ U := by intro e; subst e; rw [k48_U] at hR; exact hR rfl
        obtain ⟨e1, st1, r1, k1, ⟨L1, p1⟩, x1⟩ := h1 hv1
        simp only at p1 k1 x1
        subst p1
        obtain ⟨hmiss, mt', he, hK'⟩ := memo_resW n ch hG hN hc0 hcN k1 (hx.mono L1) x1 hR
        rw [he]
        refine ⟨e1, _, ?_, hK', ⟨L1, rfl⟩, x1⟩
        rw [hK0, ← sW_sW]
        refine memoEI_miss (mW.miss hG hA hx hm) ?_
        simp only [whnfCoreBodyI]
        rw [← fuel62]; simpa [LK, Kn, hL1] using r1
    | @loop ch _ _ _ _ _ _ _ e hx =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      by_cases hf : f = 0
      · subst hf; simp; exact res_U
      obtain ⟨F, hF, hF1⟩ := lvl_pred hf
      simp only [bZ hf, Bool.false_eq_true, if_false]
      have hs := s64 hA
      have hLK : LK fe l ch d f e = whnfCoreStepI .verified (Kn fe l) fe ch d.toNat (LK fe l ch d (f - 1)) e := by
        simp only [LK, hF, hF1]; rfl
      rw [hLK, rdX_tag hx hs]
      cases e with
      | sort u => simp (config := { decide := true }) only [tagX, if_true]; exact res_ret hK rfl hx rfl
      | fvar i ty => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_ret hK rfl hx rfl
      | forallE ty b mb => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_ret hK rfl hx rfl
      | lam ty b mb => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_ret hK rfl hx rfl
      | const c us => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_ret hK rfl hx rfl
      | lit lt => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_ret hK rfl hx rfl
      | bvar i => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_U
      | letE ty b c => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_U
      | proj sn i b =>
        simp (config := { decide := true }) only [tagX, if_true, if_false]
        have hpc := proj_child hx hs
        cases ch
        · simp only [show (cw false == 0) = true by decide, if_true]
          show Res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((Kn fe l).whnf d.toNat b >>= fun c =>
            PJ fe l d (LK fe l false d (f - 1)) sn i (.proj sn i b) c)
          refine nest48 (ih 4 0 l 0 d _ 0 0 0 mt s ht na v st _ (.whnf hpc) hK hv) ?_
          intro e1 st1 mt1 s1 ht1 na1 v1 hb k1 ⟨L1, p1⟩ x1 hv1
          rw [hb] at k1 ⊢; simp only at p1; subst p1
          exact ih 11 (cw false) l f d v 0 0 0 mt1 (s ++ L1) ht1 na1 v1 st1 _ (.proj (hx.mono L1) x1) k1 hv1
        · simp only [show (cw true == 0) = false by decide, Bool.false_eq_true, if_false]
          show Res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((Kn fe l).whnfCore true d.toNat b >>= fun c =>
            PJ fe l d (LK fe l true d (f - 1)) sn i (.proj sn i b) c)
          refine nest48 (ih 0 (cw true) l 0 d _ 0 0 0 mt s ht na v st _ (.wcore hpc) hK hv) ?_
          intro e1 st1 mt1 s1 ht1 na1 v1 hb k1 ⟨L1, p1⟩ x1 hv1
          rw [hb] at k1 ⊢; simp only at p1; subst p1
          exact ih 11 (cw true) l f d v 0 0 0 mt1 (s ++ L1) ht1 na1 v1 st1 _ (.proj (hx.mono L1) x1) k1 hv1
      | app g a =>
        simp (config := { decide := true }) only [tagX, if_true, if_false]
        generalize hh : h45 4294967296 s v = h
        generalize hm : n47 4294967296 s v 0 = q
        by_cases hhU : h = 18446744073709551615
        · subst hhU; simp; exact res_U
        by_cases hqU : q = 18446744073709551615
        · subst hqU; simp; exact res_U
        simp only [ne_of_beq_false hhU, ne_of_beq_false hqU, Bool.false_eq_true, if_false]
        obtain ⟨hlen, hhx⟩ := h45_run hs 4294967296 v _ hx (by rw [hh]; simpa [U] using hhU)
        obtain ⟨-, hq⟩ := n47_run hs 4294967296 v 0 _ hx (by rw [hm]; simpa [U] using hqU)
        rw [hh] at hhx; rw [hm] at hq
        have hqn : q.toNat = nargs (.app g a) := by
          rw [hq]; simp [nargs]; omega
        show Res _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((Kn fe l).whnfCore ch d.toNat (Expr.app g a).getAppFn >>= fun v' =>
          whnfAppI .verified (Kn fe l) fe d.toNat (LK fe l ch d (f - 1)) v' (Expr.getAppArgsC (.app g a)))
        refine nest48 (ih 0 (cw ch) l 0 d h 0 0 0 mt s ht na v st _ (.wcore hhx) hK hv) ?_
        intro e1 st1 mt1 s1 ht1 na1 v1 hb k1 ⟨L1, p1⟩ x1 hv1
        rw [hb] at k1 ⊢; simp only at p1; subst p1
        have := ih 2 (cw ch) l (f - 1) d v q 0 0 mt1 (s ++ L1) ht1 na1 v1 st1 _
          (.app x1 (hx.mono L1) (by rw [hqn]; exact Nat.le_refl _) (by simp only [nargs]; omega)) k1 hv1
        rw [hqn, nargs, rst_full, ← argsC] at this
        exact this
    | @app ch _ _ _ _ _ _ _ ev ee hv' hx hy hn =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      have hs := s64 hA
      by_cases hy0 : y = 0
      · subst hy0; simp only [beq_self_eq_true, if_true]
        exact res_ret hK (by simp [rst, whnfAppI.eq_1]; rfl) hv' rfl
      obtain ⟨Y, hY, hY1⟩ := lvl_pred hy0
      simp only [bZ hy0, Bool.false_eq_true, if_false]
      have hrst : rst ee y.toNat = argD ee Y :: rst ee Y := by rw [hY]; exact rst_succ Y ee (by simp [nargs] at hy; omega)
      have ha := arg_run hs hx (j := y - 1) (by rw [hY1]; simp [nargs] at hy; omega) (by rw [hY1]; omega)
      rw [hY1] at ha
      generalize hg : g47 4294967296 s x (y - 1) = g at ha ⊢
      by_cases hgU : g = 18446744073709551615
      · subst hgU; simp; exact res_U
      simp only [ne_of_beq_false hgU, Bool.false_eq_true, if_false]
      rw [rdX_tag hv' hs, hrst]
      by_cases hlam : ∃ ty b mb, ev = .lam ty b mb
      · obtain ⟨ty, b, mb, rfl⟩ := hlam
        simp (config := { decide := true }) only [tagX, if_true]
        obtain ⟨hb, hpw⟩ := lam_child hv' hs
        by_cases h20 : bget s (3 * bget s (3 * bget s (3 * v + 2) + 2)) = 20
        · simp only [h20, beq_self_eq_true, if_true]
          have hk : 3 * (bget s (3 * bget s (3 * v + 2) + 2)).toNat + 3 ≤ s.length := by
            have hlt : Depfree.w s (3 * v.toNat + 2) < v.toNat := by cases hv'.1; assumption
            have hlt2 : Depfree.w s (3 * Depfree.w s (3 * v.toNat + 2) + 2) < Depfree.w s (3 * v.toNat + 2) := by
              cases hv'.1; assumption
            rw [(rdh hv'.2 hs hlt).2]; have := hv'.2; omega
          have hnev := pw_never hpw hs hk h20
          rw [whnfAppI.eq_2, hnev, if_pos skip_never]
          have := ih 3 (cw ch) l f d _ x y (y - 1) mt s ht na v st _ (.peel hb hx (by omega) hy hn) hK hv
          rw [hY1, show y.toNat = Y + 1 from hY, accL_succ (by omega), accL_nil] at this
          exact this
        · simp only [ne_of_beq_false h20, Bool.false_eq_true, if_false]; exact res_U
      · have hnl : (tagX ev == 12) = false := by
          cases ev <;> simp [tagX] <;> exact hlam ⟨_, _, _, rfl⟩
        simp only [hnl, Bool.false_eq_true, if_false]
        generalize ho : d46 et cb vb s v = o
        by_cases hoU : o = 18446744073709551615
        · subst hoU; simp; exact res_U
        simp only [ne_of_beq_false hoU, Bool.false_eq_true, if_false]
        obtain ⟨hd, -, -, hhd⟩ := head_rec hK.env hs hv' (by rw [ho]; simpa [U] using hoU)
        rw [ho] at hhd
        -- the ι guard is false, else nk gave up
        have step : Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v)
              (k48 n et cb vb pt lk gw cp 2 (cw ch) l f d x (y - 1) 0 0 (mt, m32 s ht na cp 11 v (bget s (3 * g + 2)))) st
              (whnfAppI .verified (Kn fe l) fe d.toNat (LK fe l ch d f) (.app ev (argD ee Y)) (rst ee Y)) := by
          generalize hr : m32 s ht na cp 11 v (bget s (3 * g + 2)) = R
          obtain ⟨s', ht', na', v'⟩ := R
          by_cases hvU : v' = U
          · subst hvU; rw [k48_U]; exact res_U
          obtain ⟨hA', ⟨L, hL⟩, hx'⟩ := mkApp_ok hA hv' ha hr hvU
          simp only at hA' hL hx'
          have := ih 2 (cw ch) l f d x (y - 1) 0 0 mt s' ht' na' v' st _
            (.app hx' (by rw [hL]; exact hx.mono L) (by rw [hY1]; omega) hn) (hK.grow hA' hL) hvU
          rw [hY1] at this
          exact res_pre this (by simp only; exact hL)
        have fin : iotaArityOk fe (.app ev (argD ee Y)) = false →
            Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v)
              (k48 n et cb vb pt lk gw cp 2 (cw ch) l f d x (y - 1) 0 0 (mt, m32 s ht na cp 11 v (bget s (3 * g + 2)))) st
              (whnfAppI .verified (Kn fe l) fe d.toNat (LK fe l ch d f) ev (argD ee Y :: rst ee Y)) := by
          intro hiof
          rw [whnfAppI.eq_3 _ _ _ _ _ _ _ _ (fun ty b mb h => hlam ⟨ty, b, mb, h⟩)]
          simp only [pure_bind, hiof, Bool.false_eq_true, if_false]
          exact step
        rcases hhd with ⟨h0, hnone⟩ | ⟨c, us, ci, hfn, hci, h0, hhdo, hls⟩
        · subst h0; simp only [beq_self_eq_true, if_true]
          exact fin (iota_false (fun c us hc cv mI rP rules hf => by rw [hnone c us hc] at hf; cases hf))
        · have h0' : (o == 0) = false := by
            apply ne_of_beq_false; intro e; subst e; exact h0 (by simp)
          simp only [h0', Bool.false_eq_true, if_false]
          by_cases h5 : bget cb o = 5
          · simp only [h5, beq_self_eq_true, if_true]; exact res_U
          · simp only [ne_of_beq_false h5, Bool.false_eq_true, if_false]
            refine fin (iota_false (fun c' us' hc' cv mI rP rules hf => ?_))
            rw [hfn] at hc'; cases hc'
            rw [hci] at hf; cases hf
            exact h5 (beq_iff_eq.mp (kind_t hhdo.kd (by simp [kindCode])))
    | @peel ch _ _ _ _ _ _ _ te ee hx hy hwz hz hn =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      have hs := s64 hA
      by_cases hw0 : w = 0
      · subst hw0
        simp only [beq_self_eq_true, if_true, UInt64.toNat_zero, rst]
        rw [betaPeelI.eq_1]
        generalize hR : x34 (v47 4294967296 s y 0 z bnew) s ht na cp 5 0 (z - 0) x 0 = R
        obtain ⟨s', ht', na', v'⟩ := R
        by_cases hvU : v' = U
        · subst hvU; rw [k48_U]; exact res_U
        obtain ⟨st', L, r1, k1, hL, x1⟩ := pinst hK hx hy hwz hz hn hR hvU
        simp only [UInt64.toNat_zero] at k1 hL x1 r1
        have h2 := ih 1 (cw ch) l f d 0 0 0 0 mt s' ht' na' v' st' _ (.loop x1) k1 hvU
        intro hc
        obtain ⟨e2, st2, r2, k2, ⟨L2, p2⟩, x2⟩ := h2 hc
        exact ⟨e2, st2, by rw [run_bind r1]; exact r2, k2, ⟨L ++ L2, by rw [p2, hL]; simp⟩, x2⟩
      obtain ⟨W, hW, hW1⟩ := lvl_pred hw0
      simp only [bZ hw0, Bool.false_eq_true, if_false]
      have hrst : rst ee w.toNat = argD ee W :: rst ee W := by rw [hW]; exact rst_succ W ee (by simp [nargs] at hz; omega)
      generalize hg : g47 4294967296 s y (w - 1) = g
      by_cases hgU : g = 18446744073709551615
      · subst hgU; simp; exact res_U
      simp only [ne_of_beq_false hgU, Bool.false_eq_true, if_false]
      rw [rdX_tag hx hs, hrst]
      by_cases hlam : ∃ ty b mb, te = .lam ty b mb
      · obtain ⟨ty, b, mb, rfl⟩ := hlam
        simp (config := { decide := true }) only [tagX, if_true]
        obtain ⟨hb, hpw⟩ := lam_child hx hs
        by_cases h20 : bget s (3 * bget s (3 * bget s (3 * x + 2) + 2)) = 20
        · simp only [h20, beq_self_eq_true, if_true]
          have hk : 3 * (bget s (3 * bget s (3 * x + 2) + 2)).toNat + 3 ≤ s.length := by
            have hlt : Depfree.w s (3 * x.toNat + 2) < x.toNat := by cases hx.1; assumption
            have hlt2 : Depfree.w s (3 * Depfree.w s (3 * x.toNat + 2) + 2) < Depfree.w s (3 * x.toNat + 2) := by
              cases hx.1; assumption
            rw [(rdh hx.2 hs hlt).2]; have := hx.2; omega
          have hnev := pw_never hpw hs hk h20
          rw [betaPeelI.eq_2, hnev, if_pos skip_never]
          have := ih 3 (cw ch) l f d _ y z (w - 1) mt s ht na v st _ (.peel hb hy (by omega) hz hn) hK hv
          rw [hW1, accL_succ (show W < z.toNat by omega), show W + 1 = w.toNat by omega] at this
          exact this
        · simp only [ne_of_beq_false h20, Bool.false_eq_true, if_false]; exact res_U
      · have hnl : (tagX te == 12) = false := by
          cases te <;> simp [tagX] <;> exact hlam ⟨_, _, _, rfl⟩
        simp only [hnl, Bool.false_eq_true, if_false]
        rw [betaPeelI.eq_3 _ _ _ _ _ _ _ _ _ (fun ty b mb h => hlam ⟨ty, b, mb, h⟩)]
        generalize hR : x34 (v47 4294967296 s y w z bnew) s ht na cp 5 0 (z - w) x 0 = R
        obtain ⟨s', ht', na', v'⟩ := R
        by_cases hvU : v' = U
        · subst hvU; rw [k48_U, k48_U]; exact res_U
        obtain ⟨st', L, r1, k1, hL, x1⟩ := pinst hK hx hy hwz hz hn hR hvU
        simp only at k1 hL x1
        subst hL
        have hc := nest48 (n := n) (op := 2) (l := l) (f := f) (d := d) (x := y) (y := w) (z := 0) (w := 0)
          (g := fun v => whnfAppI .verified (Kn fe l) fe d.toNat (LK fe l ch d f) v (argD ee W :: rst ee W))
          (ih 1 (cw ch) l f d 0 0 0 0 mt (s ++ L) ht' na' v' st' _ (.loop x1) k1 hvU) (by
            intro e1 st1 mt1 s1 ht1 na1 v1 hb k2 ⟨L1, p1⟩ x2 hv1
            rw [hb] at k2 ⊢; simp only at p1; subst p1
            have := ih 2 (cw ch) l f d y w 0 0 mt1 (s ++ L ++ L1) ht1 na1 v1 st1 _
              (.app x2 ((hy.mono L).mono L1) (by simp [nargs] at hz ⊢; omega) hn) k2 hv1
            rw [hrst] at this; exact this)
        intro hcU
        obtain ⟨e2, st2, r2, k2, ⟨L2, p2⟩, x2⟩ := hc hcU
        exact ⟨e2, st2, by rw [run_bind r1]; exact r2, k2, ⟨L ++ L2, by rw [p2]; simp⟩, x2⟩
    | @whnf _ _ _ _ _ _ _ e hx =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      by_cases hl : l = 0
      · subst hl; simp; exact res_U
      obtain ⟨L, hL, hL1⟩ := lvl_pred hl
      simp only [bZ hl, Bool.false_eq_true, if_false]
      obtain ⟨M, hI, m0, m1, m2, m3⟩ := hK.tab
      generalize hj : y31 4294967296 mt 1 x 0 (h31 cp 1 x 0) = j
      have hlk := look48 hN hc0 hcN hI 1 x hj
      have hK0 : (Kn fe l).whnf d.toNat e = memoEI (·.whnfC) (fun st mp => { st with whnfC := mp })
          (fun d e => whnfBodyI (coreKnotI .verified fe L) fe d e) d.toNat e := by
        simp only [Kn, hL]; rfl
      rcases hlk with rfl | ⟨hjU, hb, hm⟩ | ⟨hjU, hb, hm⟩
      · simp; exact res_U
      · simp only [hjU, hb, Bool.false_eq_true, if_false]
        obtain ⟨r, hr, hrx⟩ := m1.hit hG hA hx hm
        exact res_ret hK.setv (by rw [hK0]; exact memoEI_hit hr) hrx rfl
      · simp only [hjU, hb, Bool.false_eq_true, if_false, if_true]
        have hxU := node_ne_U hA hx
        have h1 := ih 5 0 (l - 1) 4611686018427387904 d 0 0 0 0 mt s ht na x st _ (.wloop hx) hK.setv hxU
        generalize k48 n et cb vb pt lk gw cp 5 0 (l - 1) 4611686018427387904 d 0 0 0 0 (mt, s, ht, na, x) = b at h1 ⊢
        obtain ⟨mt1, s1, ht1, na1, v1⟩ := b
        intro hR
        have hv1 : v1 ≠ U := by intro e; subst e; rw [k48_U] at hR; exact hR rfl
        obtain ⟨e1, st1, r1, k1, ⟨L1, p1⟩, x1⟩ := h1 hv1
        simp only at p1 k1 x1
        subst p1
        obtain ⟨-, mt', he, hK'⟩ := memo_res1 n hG hN hc0 hcN k1 (hx.mono L1) x1 hR
        rw [he]
        refine ⟨e1, _, ?_, hK', ⟨L1, rfl⟩, x1⟩
        rw [hK0]
        refine memoEI_miss (m1.miss hG hA hx hm) ?_
        simp only [whnfBodyI]
        rw [← fuel62']; simpa [Kn, hL1] using r1
    | @wloop _ _ _ _ _ _ _ e hx =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      by_cases hf : f = 0
      · subst hf; simp; exact res_U
      obtain ⟨F, hF, hF1⟩ := lvl_pred hf
      simp only [bZ hf, Bool.false_eq_true, if_false]
      have hW : whnfLoopI (Kn fe l) fe d.toNat f.toNat e =
          ((Kn fe l).whnfCore false d.toNat e >>= fun e₁ => WS fe l d (f.toNat - 1) e₁) := by
        rw [hF, whnfLoopI.eq_2]; simp only [WS, show F + 1 - 1 = F by omega]; rfl
      rw [hW]
      refine nest48 (ih 0 0 l 0 d v 0 0 0 mt s ht na v st _ (.wcore (ch := false) hx) hK hv) ?_
      intro e1 st1 mt1 s1 ht1 na1 v1 hb k1 ⟨L1, p1⟩ x1 hv1
      rw [hb] at k1 ⊢
      exact ih 6 0 l f d 0 0 0 0 mt1 s1 ht1 na1 v1 st1 _ (.wstep x1 hf) k1 hv1
    | @wstep _ _ _ _ _ _ _ e hx hf =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      have hs := s64 hA
      have go : (∀ c b, e ≠ .app (.const c []) b) → (∀ c a b, e ≠ .app (.app (.const c []) a) b) →
          Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v)
            (k48 n et cb vb pt lk gw cp 10 0 l f d 0 0 0 0 (mt, s, ht, na, v)) st (WS fe l d (f.toNat - 1) e) := by
        intro h1 h2
        have hW : WS fe l d (f.toNat - 1) e = (reduceNatI (Kn fe l) fe d.toNat e >>= fun r => match r with
            | some e₂ => whnfLoopI (Kn fe l) fe d.toNat (f.toNat - 1) e₂
            | none => WU fe l d (f.toNat - 1) e) := rfl
        intro hc
        obtain ⟨e2, st2, r2, k2, p2, x2⟩ := ih 10 0 l f d 0 0 0 0 mt s ht na v st _ (.wunf hx hf) hK hv hc
        exact ⟨e2, st2, by rw [hW, run_bind (rn_none h1 h2)]; exact r2, k2, p2, x2⟩
      rw [rdX_tag hx hs]
      by_cases happ : ∃ f1 b, e = .app f1 b
      · obtain ⟨f1, b, rfl⟩ := happ
        simp (config := { decide := true }) only [tagX, if_true]
        have hf1 := (app_child hx hs).1
        rw [rdX_tag hf1 hs]
        by_cases hc : ∃ c us, f1 = .const c us
        · obtain ⟨c, us, rfl⟩ := hc
          simp (config := { decide := true }) only [tagX, if_true]
          by_cases h9 : bget s (3 * bget s (3 * bget s (3 * v + 1) + 2)) = 9
          · simp only [h9, beq_self_eq_true, if_true]; exact res_U
          simp only [ne_of_beq_false h9, Bool.false_eq_true, if_false]
          have hus := const_levels hf1 hs h9
          exact go (fun c' b' h => by cases h; exact hus rfl) (fun c' a' b' h => by cases h)
        have hnc : (tagX f1 == 8) = false := by cases f1 <;> simp [tagX] <;> exact hc ⟨_, _, rfl⟩
        simp only [hnc, Bool.false_eq_true, if_false]
        by_cases ha : ∃ f2 a, f1 = .app f2 a
        · obtain ⟨f2, a, rfl⟩ := ha
          simp (config := { decide := true }) only [tagX, if_true]
          have hf2 := (app_child hf1 hs).1
          rw [rdX_tag hf2 hs]
          by_cases hc2 : ∃ c us, f2 = .const c us
          · obtain ⟨c, us, rfl⟩ := hc2
            simp (config := { decide := true }) only [tagX, if_true]
            by_cases h9 : bget s (3 * bget s (3 * bget s (3 * bget s (3 * v + 1) + 1) + 2)) = 9
            · simp only [h9, beq_self_eq_true, if_true]; exact res_U
            simp only [ne_of_beq_false h9, Bool.false_eq_true, if_false]
            have hus := const_levels hf2 hs h9
            exact go (fun c' b' h => by cases h) (fun c' a' b' h => by cases h; exact hus rfl)
          have hnc2 : (tagX f2 == 8) = false := by cases f2 <;> simp [tagX] <;> exact hc2 ⟨_, _, rfl⟩
          simp only [hnc2, Bool.false_eq_true, if_false]
          exact go (fun c' b' h => by cases h) (fun c' a' b' h => by cases h; exact hc2 ⟨_, _, rfl⟩)
        have hna : (tagX f1 == 11) = false := by cases f1 <;> simp [tagX] <;> exact ha ⟨_, _, rfl⟩
        simp only [hna, Bool.false_eq_true, if_false]
        exact go (fun c' b' h => by cases h; exact hc ⟨_, _, rfl⟩) (fun c' a' b' h => by cases h; exact ha ⟨_, _, rfl⟩)
      have hna : (tagX e == 11) = false := by cases e <;> simp [tagX] <;> exact happ ⟨_, _, rfl⟩
      simp only [hna, Bool.false_eq_true, if_false]
      exact go (fun c' b' h => happ ⟨_, _, h⟩) (fun c' a' b' h => happ ⟨_, _, h⟩)
    | @wunf _ _ _ _ _ _ _ e hx hf =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      have hs := s64 hA
      obtain ⟨F, hF, hF1⟩ := lvl_pred hf
      have hWU : WU fe l d (f.toNat - 1) e = (unfoldDefinitionI fe e >>= fun r => match r with
          | some e₂ => whnfLoopI (Kn fe l) fe d.toNat (f.toNat - 1) e₂
          | none => pure e) := rfl
      rw [hWU]
      have ret_none : (∀ c us, e.getAppFn = .const c us →
          ∀ cv v hh, fe.find? c = some (.defnInfo cv v hh) → us.length ≠ cv.levelParams.length) →
          Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) (mt, s, ht, na, v) st (unfoldDefinitionI fe e >>= fun r =>
            match r with
            | some e₂ => whnfLoopI (Kn fe l) fe d.toNat (f.toNat - 1) e₂
            | none => pure e) :=
        fun h => res_ret hK (by rw [run_bind (unf_none h)]; rfl) hx rfl
      generalize ho : d46 et cb vb s v = o
      by_cases hoU : o = 18446744073709551615
      · subst hoU; simp; exact res_U
      simp only [ne_of_beq_false hoU, Bool.false_eq_true, if_false]
      have hoU' : d46 et cb vb s v ≠ U := by rw [ho]; simpa [U] using hoU
      obtain ⟨hd, hh, hlen, hm⟩ := d46_ok (cb := cb) (et := et) (vb := vb) hs hx hoU'
      obtain ⟨hd', hh', -, hr⟩ := head_rec hK.env hs hx hoU'
      rw [hh] at hh'; subst hh'
      rw [ho] at hr
      rcases hr with ⟨h0, hnone⟩ | ⟨c, us, ci, hfn, hci, h0, hhd, hls⟩
      · subst h0; simp only [beq_self_eq_true, if_true]
        exact ret_none (fun c us hc cv v hh hf' => by rw [hnone c us hc] at hf'; cases hf')
      have h0' : (o == 0) = false := by apply ne_of_beq_false; intro e; subst e; exact h0 (by simp)
      simp only [h0', Bool.false_eq_true, if_false]
      rcases (Decidable.em (bget cb o = 1)).symm with h1 | h1
      · simp only [ne_of_beq_false h1, Bool.false_eq_true, if_false]
        refine ret_none (fun c' us' hc' cv v hh hf' => ?_)
        rw [hfn] at hc'; cases hc'; rw [hci] at hf'; cases hf'
        exact absurd (beq_iff_eq.mp (kind_t hhd.kd (by simp [kindCode]))) h1
      simp only [h1, beq_self_eq_true, if_true]
      have hk1 : kindCode ci = 1 := kind_of hhd.kd (by decide) (by rw [h1]; rfl)
      obtain ⟨cv, val, hint, rfl⟩ : ∃ cv val hint, ci = .defnInfo cv val hint := by
        cases ci <;> simp [kindCode] at hk1; exact ⟨_, _, _, rfl⟩
      rw [hh]
      generalize hln : l47 4294967296 s (bget s (3 * hd + 2)) 0 = ln
      by_cases hlnU : ln = 18446744073709551615
      · subst hlnU; simp; exact res_U
      simp only [ne_of_beq_false hlnU, Bool.false_eq_true, if_false]
      obtain ⟨hln1, hlt⟩ := l47_run hs 4294967296 _ 0 us hls (by rw [hln]; simpa [U] using hlnU)
      rw [hln] at hln1
      have hbd := hhd.bd
      have hlc := hK.env.lc
      have hnp : (bget cb (o + 2)).toNat = cv.levelParams.length := by
        rw [show (o + 2 : UInt64) = o + UInt64.ofNat 2 from rfl, rd_off (by simp [ConstantInfo.toConstantVal] at hbd; omega)]
        exact hhd.np
      have hlnN : ln.toNat = us.length := by rw [hln1]; simp; omega
      rcases (Decidable.em (ln = bget cb (o + 2))).symm with heq | heq
      · simp only [ne_of_beq_false heq, Bool.false_eq_true, if_false]
        refine ret_none (fun c' us' hc' cv' v' hh' hf' => ?_)
        rw [hfn] at hc'; cases hc'; rw [hci] at hf'; cases hf'
        intro hl; apply heq; apply UInt64.toNat_inj.mp; rw [hlnN, hnp]; exact hl
      simp only [heq, beq_self_eq_true, if_true]
      have hlen' : us.length = cv.levelParams.length := by rw [← hlnN, heq, hnp]
      have hname : nms[(bget s (3 * hd + 1)).toNat]? = some c := by rw [hfn] at hm; exact hm.1
      generalize hq : n47 4294967296 s v 0 = q
      by_cases hqU : q = 18446744073709551615
      · subst hqU; simp; exact res_U
      simp only [ne_of_beq_false hqU, Bool.false_eq_true, if_false]
      obtain ⟨-, hq1⟩ := n47_run hs 4294967296 v 0 e hx (by rw [hq]; simpa [U] using hqU)
      rw [hq] at hq1
      have hqn : q.toNat = e.getAppArgs.length := by rw [hq1]; simp; omega
      generalize hR : c40 et cb vb s ht na cp (bget s (3 * hd + 1)) (bget s (3 * hd + 2)) = R
      obtain ⟨s', ht', na', v'⟩ := R
      by_cases hvU : v' = U
      · subst hvU; rw [b47_U, k48_U]; exact res_U
      obtain ⟨cv', v'', hh'', t, hF', hpre, hA', hX⟩ := c40_ok hK.env hG.inj hG.nl hA hname hls hR hvU
      rw [hci] at hF'; cases hF'
      simp only at hpre hA' hX
      generalize hB : b47 4294967296 (s', ht', na', v') cp v q = B
      obtain ⟨s2, ht2, na2, v2⟩ := B
      by_cases hv2 : v2 = U
      · subst hv2; rw [k48_U]; exact res_U
      have hb := b47_run (e := e) 4294967296 (s', ht', na', v') q _ s ⟨t, hpre⟩ hx hA' hX (by omega) (by omega)
        (by rw [hB]; exact hv2)
      rw [hB] at hb
      obtain ⟨hA2, ⟨L2, p2⟩, hX2⟩ := hb
      simp only at hA2 p2 hX2
      rw [hqn, rst_full, ← Expr.instLevelParams_spec] at hX2
      obtain ⟨st', rc, kc⟩ := cval_ok (us := us) hK hci
      have hK2 : KR nms lits fe cp NN NM et cb vb pt lk gw (mt, s2, ht2, na2, v2) st' :=
        kc.grow (L := t ++ L2) hA2 (by rw [p2, hpre]; simp)
      have := ih 5 0 l (f - 1) d 0 0 0 0 mt s2 ht2 na2 v2 st' _ (.wloop hX2) hK2 hv2
      rw [hF1] at this
      intro hc
      obtain ⟨e2, st2, r2, k2, ⟨L3, p3⟩, x2⟩ := this hc
      refine ⟨e2, st2, ?_, k2, ⟨t ++ L2 ++ L3, by rw [p3, p2, hpre]; simp⟩, x2⟩
      rw [run_bind (unf_some hfn hci hlen' rc)]
      rw [show f.toNat - 1 = F by omega]; exact r2
    | @proj ch _ _ _ _ _ _ _ k sn i pe c hx hc =>
      exact k48_proj hG n hK hv hx hc
    | @infer _ _ _ _ _ _ _ e hx =>
      simp (config := { decide := true }) only [k48, bU hv, Bool.false_eq_true, if_false, if_true]
      have hs := s64 hA
      by_cases hl : l = 0
      · subst hl; simp; exact res_U
      obtain ⟨L, hL, hL1⟩ := lvl_pred hl
      simp only [bZ hl, Bool.false_eq_true, if_false]
      obtain ⟨M, hI, m0, m1, m2, m3⟩ := hK.tab
      generalize hj : y31 4294967296 mt 2 x 0 (h31 cp 2 x 0) = j
      have hlk := look48 hN hc0 hcN hI 2 x hj
      have hK0 : (Kn fe l).infer d.toNat e = memoEI (·.inferC) (fun st mp => { st with inferC := mp })
          (fun d e => inferBodyI .verified (coreKnotI .verified fe L) fe d e) d.toNat e := by
        simp only [Kn, hL]; rfl
      rcases hlk with rfl | ⟨hjU, hb, hm⟩ | ⟨hjU, hb, hm⟩
      · simp; exact res_U
      · simp only [hjU, hb, Bool.false_eq_true, if_false]
        obtain ⟨r, hr, hrx⟩ := m2.hit hG hA hx hm
        exact res_ret hK.setv (by rw [hK0]; exact memoEI_hit hr) hrx rfl
      simp only [hjU, hb, Bool.false_eq_true, if_false, if_true]
      have hmiss := m2.miss hG hA hx hm
      -- the body result `b` (before the memo write) and its run, then the write
      have fin : ∀ (b : T5) (r : Expr) (st1 : CState), b.2.2.2.2 ≠ U →
          (inferBodyI .verified (coreKnotI .verified fe L) fe d.toNat e).run st = .ok (r, st1) →
          KR nms lits fe cp NN NM et cb vb pt lk gw b st1 → (∃ L, b.2.1 = s ++ L) → ExIn nms lits b.2.1 b.2.2.2.2.toNat r →
          Res nms lits fe cp NN NM et cb vb pt lk gw (mt, s, ht, na, v) (k48 n et cb vb pt lk gw cp 8 0 0 0 0 2 x 0 0 b) st
            ((Kn fe l).infer d.toNat e) := by
        intro b r st1 hbU hrun k1 ⟨L1, p1⟩ x1
        obtain ⟨mt1, s1, ht1, na1, v1⟩ := b
        simp only at p1 k1 x1 hbU
        subst p1
        intro hR
        obtain ⟨-, mt', he, hK'⟩ := memo_res2 n hG hN hc0 hcN k1 (hx.mono L1) x1 hR
        rw [he]
        exact ⟨r, _, by rw [hK0]; exact memoEI_miss hmiss hrun, hK', ⟨L1, rfl⟩, x1⟩
      rw [rdX_tag hx hs]
      cases e with
      | sort u =>
        simp (config := { decide := true }) only [tagX, if_true]
        generalize hr : m32 s ht na cp 1 (bget s (3 * x + 1)) 0 = R
        obtain ⟨s1, ht1, na1, v1⟩ := R
        by_cases hv1 : v1 = U
        · subst hv1; rw [k48_U, k48_U]; exact res_U
        obtain ⟨hA1, ⟨L1, p1⟩, hu1⟩ := mkSucc_ok hA (rdX_sort hx hs) hr hv1
        simp only at hA1 p1 hu1
        cases n with
        | zero => simp only [k48]; exact res_U
        | succ n' =>
          rw [k48_9 n' hv1]
          generalize hr2 : m32 s1 ht1 na1 cp 7 v1 0 = R2
          obtain ⟨s2, ht2, na2, v2⟩ := R2
          by_cases hv2 : v2 = U
          · subst hv2; rw [k48_U]; exact res_U
          obtain ⟨hA2, ⟨L2, p2⟩, hx2⟩ := mkSort_ok (lits := lits) hA1 hu1 hr2 hv2
          simp only at hA2 p2 hx2
          exact fin (mt, s2, ht2, na2, v2) _ st hv2 rfl (hK.grow (L := L1 ++ L2) hA2 (by rw [p2, p1]; simp))
            ⟨L1 ++ L2, by rw [p2, p1]; simp⟩ hx2
      | fvar i ty =>
        simp (config := { decide := true }) only [tagX, if_true, if_false]
        by_cases hlt : bget s (3 * x + 1) < d
        · simp only [hlt, if_true]
          have hi := rdX_fvar hx hs
          have hty := rdX_fvarT hx hs
          have hlt' : i < d.toNat := by rw [← hi]; exact UInt64.lt_iff_toNat_lt.mp hlt
          exact fin _ ty st (node_ne_U hA hty) (by simp [inferBodyI, hlt']; rfl) hK.setv ⟨[], by simp⟩ hty
        · simp only [hlt, if_false]; exact res_U
      | const c us =>
        simp (config := { decide := true }) only [tagX, if_true, if_false]
        obtain ⟨hname, hls⟩ := rdX_const hx hs
        have hf := f38_ok (F := fe.find?) hK.env hname
        cases hci : fe.find? c with
        | none =>
          rw [hci] at hf; simp only at hf; rw [hf]; simp; exact res_U
        | some ci =>
          rw [hci] at hf; obtain ⟨hf0, hhd⟩ := hf
          generalize ho : f38 et cb vb (bget s (3 * x + 1)) = o at hf0 hhd
          have h0' : (o == 0) = false := by apply ne_of_beq_false; intro e; subst e; exact hf0 rfl
          simp only [h0', Bool.false_eq_true, if_false]
          by_cases h6 : bget cb o = 6
          · simp only [h6, beq_self_eq_true, if_true]; exact res_U
          simp only [ne_of_beq_false h6, Bool.false_eq_true, if_false]
          have htw : ci.isTowerEntry = false := by
            cases ci <;> simp [ConstantInfo.isTowerEntry]
            exact h6 (beq_iff_eq.mp (kind_t hhd.kd (by simp [kindCode])))
          generalize hln : l47 4294967296 s (bget s (3 * x + 2)) 0 = ln
          by_cases hlnU : ln = 18446744073709551615
          · subst hlnU; simp; exact res_U
          simp only [ne_of_beq_false hlnU, Bool.false_eq_true, if_false]
          obtain ⟨hln1, hlt⟩ := l47_run hs 4294967296 _ 0 us hls (by rw [hln]; simpa [U] using hlnU)
          rw [hln] at hln1
          have hbd := hhd.bd
          have hlc := hK.env.lc
          have hnp : (bget cb (o + 2)).toNat = ci.toConstantVal.levelParams.length := by
            rw [show (o + 2 : UInt64) = o + UInt64.ofNat 2 from rfl, rd_off (by omega)]
            exact hhd.np
          have hlnN : ln.toNat = us.length := by rw [hln1]; simp; omega
          by_cases heq : ln = bget cb (o + 2)
          · simp only [heq, beq_self_eq_true, if_true]
            have hlen' : us.length = ci.toConstantVal.levelParams.length := by rw [← hlnN, heq, hnp]
            generalize hR : c39 et cb vb s ht na cp (bget s (3 * x + 1)) (bget s (3 * x + 2)) = R
            obtain ⟨s', ht', na', v'⟩ := R
            by_cases hvU : v' = U
            · subst hvU; rw [k48_U]; exact res_U
            obtain ⟨ci', t', hF', hpre, hA', hX⟩ := c39_ok' hK.env hG.inj hG.nl hA hname hls hR hvU
            rw [hci] at hF'; cases hF'
            simp only at hpre hA' hX
            obtain ⟨st', rc, kc⟩ := ctyp_ok (us := us) hK hci
            exact fin _ _ st' hvU (by rw [infer_const hci htw hlen']; exact rc) (kc.grow hA' hpre) ⟨t', hpre⟩ hX
          · simp only [ne_of_beq_false heq, Bool.false_eq_true, if_false]; exact res_U
      | lit lt =>
        simp (config := { decide := true }) only [tagX, if_true, if_false]
        have hl1 : lits[Depfree.w s (3 * x.toNat + 1)]? = some lt := by cases hx.1; assumption
        have hi : (bget s (3 * x + 1)).toNat = Depfree.w s (3 * x.toNat + 1) := (rdx hx.2 hs).2.1
        have hk : (bget lk (bget s (3 * x + 1))).toNat = lkd lt := by
          have e0 : (bget lk (bget s (3 * x + 1))).toNat = Depfree.w lk (bget s (3 * x + 1)).toNat := rfl
          rw [e0, hi]; exact hK.lkr _ _ hl1
        generalize bget lk (bget s (3 * x + 1)) = g at hk ⊢
        have key : (bget gw g == 1) = true → bget gw (g + 2) ≠ U → ∃ N, nms[(bget gw (g + 2)).toNat]? = some N ∧
            (inferBodyI .verified (coreKnotI .verified fe L) fe d.toNat (.lit lt)).run st = .ok (.const N [], st) := by
          intro h1 h2
          have h1' : (bget gw g).toNat = 1 := by rw [beq_iff_eq.mp h1]; rfl
          have h2' : (bget gw (g + 2)).toNat ≠ 18446744073709551615 := by
            intro h; apply h2; apply UInt64.toNat_inj.mp; rw [h]; rfl
          obtain ⟨gr0, gr1⟩ := hK.gr
          cases lt with
          | natVal k =>
            have g0 : g = 0 := UInt64.toNat_inj.mp (by simpa [lkd] using hk)
            subst g0
            have hnat : natLitF fe.find? = true := by
              have : b2n (natLitF fe.find?) = 1 := by rw [← gr0]; exact h1'
              cases hb : natLitF fe.find? <;> simp [b2n, hb] at this ⊢
            refine ⟨natName, hK.gn h2', ?_⟩
            simp only [inferBodyI, natLit_eq, hnat, if_true]; rfl
          | strVal k =>
            have g1 : g = 1 := UInt64.toNat_inj.mp (by simpa [lkd] using hk)
            subst g1
            have hstr : strLitF fe.find? = true := by
              have : b2n (strLitF fe.find?) = 1 := by rw [← gr1]; exact h1'
              cases hb : strLitF fe.find? <;> simp [b2n, hb] at this ⊢
            refine ⟨stringName, hK.gs h2', ?_⟩
            simp only [inferBodyI, strLit_eq, hstr, if_true]; rfl
        by_cases hf : (bget gw g == 1) = true
        case neg => simp only [hf, Bool.false_eq_true, if_false]; exact res_U
        simp only [hf, if_true]
        generalize hni : bget gw (g + 2) = ni at key ⊢
        by_cases hniU : ni = U
        · subst hniU; simp [U]; exact res_U
        simp only [bU hniU, Bool.false_eq_true, if_false]
        obtain ⟨N, hn, hrun⟩ := key hf hniU
        generalize hr : m32 s ht na cp 9 0 0 = R
        obtain ⟨s1, ht1, na1, v1⟩ := R
        by_cases hv1 : v1 = U
        · subst hv1; simp [U]; exact res_U
        simp only [bU hv1, Bool.false_eq_true, if_false]
        obtain ⟨hA1, ⟨L1, p1⟩, hl1', hb1⟩ := mkNil_ok (nms := nms) hA hr hv1
        simp only at hA1 p1 hl1' hb1
        generalize hr2 : m32 s1 ht1 na1 cp 8 ni v1 = R2
        obtain ⟨s2, ht2, na2, v2⟩ := R2
        by_cases hv2 : v2 = U
        · subst hv2; rw [k48_U]; exact res_U
        obtain ⟨hA2, ⟨L2, p2⟩, hx2⟩ := mkConst0_ok (lits := lits) hA1 hn hl1' hb1 hr2 hv2
        simp only at hA2 p2 hx2
        exact fin (mt, s2, ht2, na2, v2) _ st hv2 hrun (hK.grow (L := L1 ++ L2) hA2 (by rw [p2, p1]; simp))
          ⟨L1 ++ L2, by rw [p2, p1]; simp⟩ hx2
      | _ => simp (config := { decide := true }) only [tagX, if_true, if_false]; exact res_U

end

end Depfree

