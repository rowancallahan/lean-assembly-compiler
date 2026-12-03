import Depfree.EnvTab
import Depfree.ILPInternPf2
import ConLeche.Cached.StateC
import ConLeche.Verify.Cached.OpsC

/-! DEPFREE M3b slice 1 proofs: the environment relation `EnvRel` and the accessors `f38` (= `FEnv.find?`) and
`c39` (= the value of `constTyAtM`).

`EnvRel nms lits s cb et vb F` is stated against an abstract lookup `F : Name → Option ConstantInfo` (instantiated
with `fe.find?`), so it does not depend on `FEnv`'s internals (overlay, base layer). Only name ids matter: every
query nk makes is by id. -/

set_option linter.unusedVariables false
set_option linter.deprecated false

namespace Depfree
open ConLeche

/-! ## Truncating the level lists is exact (`Level.subst.go` zips) -/

theorem go_take : ∀ (ks : List Name) (vs : List Level) (a b : Nat), min ks.length vs.length ≤ a →
    min ks.length vs.length ≤ b → ∀ n, Level.subst.go (ks.take a) (vs.take b) n = Level.subst.go ks vs n
  | [], vs, a, b, _, _, n => by simp [Level.subst.go]
  | k :: ks, [], a, b, _, _, n => by simp [Level.subst.go]
  | k :: ks, v :: vs, 0, b, h, _, n => by simp at h
  | k :: ks, v :: vs, a + 1, 0, _, h, n => by simp at h
  | k :: ks, v :: vs, a + 1, b + 1, ha, hb, n => by
    simp only [List.take_succ_cons, Level.subst.go]
    rw [go_take ks vs a b (by simp at ha ⊢; omega) (by simp at hb ⊢; omega)]

theorem subst_cong {ks ks' : List Name} {vs vs' : List Level}
    (h : ∀ n, Level.subst.go ks vs n = Level.subst.go ks' vs' n) : ∀ l, Level.subst ks vs l = Level.subst ks' vs' l
  | .zero => rfl
  | .succ l => by simp [Level.subst, subst_cong h l]
  | .max a b => by simp [Level.subst, subst_cong h a, subst_cong h b]
  | .imax a b => by simp [Level.subst, subst_cong h a, subst_cong h b]
  | .param n => by simp [Level.subst, h]

theorem ilp_cong {ks ks' : List Name} {vs vs' : List Level}
    (h : ∀ n, Level.subst.go ks vs n = Level.subst.go ks' vs' n) :
    ∀ e : Expr, e.instantiateLevelParams ks vs = e.instantiateLevelParams ks' vs' := by
  have hs := subst_cong h
  have hp : ∀ pw, Level.substPW ks vs pw = Level.substPW ks' vs' pw := by intro pw; simp [Level.substPW, h]
  intro e
  induction e <;> simp_all [Expr.instantiateLevelParams]

/-! ## The relation -/

def kindCode : ConstantInfo → Nat
  | .axiomInfo .. => 0 | .defnInfo .. => 1 | .thmInfo .. => 2 | .indInfo .. => 3 | .ctorInfo .. => 4
  | .recInfo .. => 5 | .projInfo .. => 6

def b2n (b : Bool) : Nat := if b then 1 else 0

def hintC : ReducibilityHint → Nat
  | .opaque => 0 | .abbrev => 1 | .regular _ => 2

def hintH : ReducibilityHint → Nat
  | .regular k => k | _ => 0

def fireC : RecRuleFire → Nat
  | .inert => 0 | .plain => 1 | .nested .. => 2

/-- a nested rule's stored instantiations: the level list node and the pin nodes -/
def FireAt (nms : List Name) (lits : List Literal) (s cb : Buf) (q : Nat) : RecRuleFire → Prop
  | .nested lv ps => LsAt nms s (w cb (q + 8)) lv ∧ 3 * w cb (q + 8) + 3 ≤ s.length ∧ w cb (q + 9) = ps.length ∧
      ∀ j (h : j < ps.length), ExIn nms lits s (w cb (w cb (q + 10) + j)) ps[j]
  | _ => True

/-- the 11-word rule record at `q` encodes `rl` -/
structure RuleAt (nms : List Name) (lits : List Literal) (s cb : Buf) (q : Nat) (rl : RecRule) : Prop where
  ct : nms[w cb q]? = some rl.ctor
  nf : w cb (q + 1) = rl.nfields
  cp : w cb (q + 2) = rl.ctorParams
  fi : w cb (q + 3) = fireC rl.fire
  kk : w cb (q + 4) = b2n rl.k
  et : w cb (q + 5) = b2n rl.eta
  cm : w cb (q + 6) = b2n rl.compareParams
  rh : ExIn nms lits s (w cb (q + 7)) rl.rhs
  fa : FireAt nms lits s cb q rl.fire

/-- the kind fields at `p` (= `o + 4 + nLP`) encode `ci`'s (the fields CoreC reads) -/
def KdAt (nms : List Name) (lits : List Literal) (s cb : Buf) (p : Nat) : ConstantInfo → Prop
  | .defnInfo _ v h => ExIn nms lits s (w cb p) v ∧ w cb (p + 1) = hintC h ∧ w cb (p + 2) = hintH h
  | .ctorInfo _ nP nF => w cb p = nP ∧ w cb (p + 1) = nF
  | .indInfo _ c => w cb p = b2n c.eta ∧ (c.eta = true → nms[w cb (p + 1)]? = some c.etaCtor) ∧
      w cb (p + 2) = c.etaParams ∧ w cb (p + 3) = c.etaFields ∧ w cb (p + 4) = b2n c.unitlike ∧
      w cb (p + 5) = c.unitParams
  | .recInfo _ mI rP rules => w cb p = mI ∧ w cb (p + 1) = rP ∧ w cb (p + 2) = rules.length ∧
      p + 3 + 11 * rules.length ≤ cb.length ∧
      ∀ j (h : j < rules.length), RuleAt nms lits s cb (p + 3 + 11 * j) rules[j]
  | .projInfo t => w cb p = t.numParams ∧ nms[w cb (p + 1)]? = some t.ctor ∧ w cb (p + 2) = t.numFields ∧
      LvIn nms s (w cb (p + 3)) t.structSort ∧ w cb (p + 4) = t.off ∧ nms[w cb (p + 5)]? = some t.structName ∧
      w cb (p + 6) = t.bodies.size ∧ w cb (p + 7) = t.guards.length ∧
      p + 8 + t.bodies.size + t.guards.length ≤ cb.length ∧
      (∀ j (h : j < t.bodies.size), ExIn nms lits s (w cb (p + 8 + j)) t.bodies[j]) ∧
      ∀ j (h : j < t.guards.length), LvIn nms s (w cb (p + 8 + t.bodies.size + j)) t.guards[j]
  | _ => True

theorem FireAt.mono {nms : List Name} {lits : List Literal} {s cb : Buf} {q : Nat} {f : RecRuleFire}
    (h : FireAt nms lits s cb q f) (t : Buf) : FireAt nms lits (s ++ t) cb q f := by
  cases f with
  | nested lv ps =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1.mono t h2, by simp; omega, h3, fun j hj => (h4 j hj).mono t⟩
  | _ => trivial

theorem KdAt.mono {nms : List Name} {lits : List Literal} {s cb : Buf} {p : Nat} {ci : ConstantInfo}
    (h : KdAt nms lits s cb p ci) (t : Buf) : KdAt nms lits (s ++ t) cb p ci := by
  cases ci with
  | defnInfo _ v hh => exact ⟨h.1.mono t, h.2⟩
  | recInfo _ mI rP rules =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, h2, h3, h4, fun j hj => ?_⟩
    have r := h5 j hj
    exact ⟨r.ct, r.nf, r.cp, r.fi, r.kk, r.et, r.cm, r.rh.mono t, r.fa.mono t⟩
  | projInfo tb =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    exact ⟨h1, h2, h3, h4.mono t, h5, h6, h7, h8, h9, fun j hj => (h10 j hj).mono t, fun j hj => (h11 j hj).mono t⟩
  | _ => exact h

/-- the record header at offset `o` of `cb` encodes `ci` (kind, level params, type) -/
structure HdAt (nms : List Name) (lits : List Literal) (s cb : Buf) (o : Nat) (ci : ConstantInfo) : Prop where
  kd : w cb o = kindCode ci
  np : w cb (o + 2) = ci.toConstantVal.levelParams.length
  lp : ∀ j, j < ci.toConstantVal.levelParams.length → nms[w cb (o + 3 + j)]? = ci.toConstantVal.levelParams[j]?
  ty : ExIn nms lits s (w cb (o + 3 + ci.toConstantVal.levelParams.length)) ci.toConstantVal.type
  bd : o + 4 + ci.toConstantVal.levelParams.length ≤ cb.length
  kf : KdAt nms lits s cb (o + 4 + ci.toConstantVal.levelParams.length) ci

/-- the visible record of name id `i`, if any -/
def Look (et cb : Buf) (vb i : Nat) : Option Nat :=
  if i < et.length ∧ w et i ≠ 0 ∧ w cb (w et i + 1) < vb then some (w et i) else none

/-- `et`/`cb` (visibility bound `vb`) encode the lookup `F`, on every name of `nms` -/
structure EnvRel (nms : List Name) (lits : List Literal) (s cb et : Buf) (vb : Nat)
    (F : Name → Option ConstantInfo) : Prop where
  le : et.length < 2 ^ 64
  lc : cb.length < 2 ^ 63
  eb : ∀ i, i < et.length → w et i < cb.length
  ok : ∀ i n, nms[i]? = some n → match F n with
    | none => Look et cb vb i = none
    | some ci => ∃ o, Look et cb vb i = some o ∧ HdAt nms lits s cb o ci

theorem HdAt.mono {nms : List Name} {lits : List Literal} {s cb : Buf} {o : Nat} {ci : ConstantInfo}
    (h : HdAt nms lits s cb o ci) (t : Buf) : HdAt nms lits (s ++ t) cb o ci :=
  ⟨h.kd, h.np, h.lp, h.ty.mono t, h.bd, h.kf.mono t⟩

/-- the arena only grows: the relation survives -/
theorem EnvRel.mono {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb : Nat}
    {F : Name → Option ConstantInfo} (h : EnvRel nms lits s cb et vb F) (t : Buf) : EnvRel nms lits (s ++ t) cb et vb F := by
  refine ⟨h.le, h.lc, h.eb, fun i n hn => ?_⟩
  have := h.ok i n hn
  split at this
  · exact this
  · obtain ⟨o, h1, h2⟩ := this; exact ⟨o, h1, h2.mono t⟩

/-! ## `f38` = `Look` -/

theorem f38_eq {et cb : Buf} {vb i : UInt64} (hle : et.length < 2 ^ 64) (hlc : cb.length < 2 ^ 63)
    (heb : ∀ i, i < et.length → w et i < cb.length) :
    (f38 et cb vb i).toNat = (Look et cb vb.toNat i.toNat).getD 0 := by
  unfold f38 Look
  have hi : (i < bsize et) ↔ i.toNat < et.length := by
    simp [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt hle]
  by_cases h1 : i.toNat < et.length
  · have hw := heb _ h1
    have ho : (bget et i).toNat = w et i.toNat := rfl
    rw [if_pos (hi.mpr h1)]
    by_cases h2 : w et i.toNat = 0
    · have : bget et i = 0 := UInt64.toNat_inj.mp (by rw [ho, h2]; rfl)
      simp [this, h2]
    · have hne : (bget et i == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; apply h2; rw [← ho, h]; rfl
      have hc : (bget cb (bget et i + 1)).toNat = w cb (w et i.toNat + 1) := by
        have h1' : (bget et i + 1).toNat = (bget et i).toNat + 1 := by
          rw [UInt64.toNat_add]; rw [ho] at *; simp; omega
        show (cb.getD (bget et i + 1).toNat 0).toNat = (cb.getD ((bget et i).toNat + 1) 0).toNat
        rw [h1']
      simp only [hne, Bool.false_eq_true, if_false]
      by_cases h3 : w cb (w et i.toNat + 1) < vb.toNat
      · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, hc]; exact h3), if_pos ⟨h1, h2, h3⟩]; simp [ho]
      · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, hc]; exact h3), if_neg (by omega)]; rfl
  · rw [if_neg (fun h => h1 (hi.mp h)), if_neg (by omega)]; rfl

/-! ## The two copy loops -/

/-- `xs` are level nodes encoding `us`, pointwise -/
inductive LvL (nms : List Name) (s : Buf) : Buf → List Level → Prop
  | nil : LvL nms s [] []
  | cons {x : UInt64} {u : Level} {xs : Buf} {us : List Level} : LvIn nms s x.toNat u → LvL nms s xs us →
      LvL nms s (x :: xs) (u :: us)

theorem LvL.len {nms : List Name} {s xs : Buf} {us : List Level} (h : LvL nms s xs us) : xs.length = us.length := by
  induction h <;> simp_all

theorem LvL.get {nms : List Name} {s xs : Buf} {us : List Level} (h : LvL nms s xs us) :
    ∀ (m : Nat) (hm : m < us.length), LvIn nms s (xs.getD m 0).toNat us[m] := by
  induction h with
  | nil => intro m hm; simp at hm
  | cons hx _ ih =>
    intro m hm
    cases m with
    | zero => simpa using hx
    | succ m => simpa using ih m (by simp at hm; omega)

theorem k38_run (cb : Buf) : ∀ (n : Nat) (p m : UInt64) (kb : Buf), m.toNat ≤ n → p.toNat + m.toNat < 2 ^ 64 →
    k38 n cb p m kb = kb ++ (List.range m.toNat).map (fun j => cb.getD (p.toNat + j) 0)
  | 0, p, m, kb, hm, _ => by
    have : m.toNat = 0 := by omega
    simp [k38, this]
  | n + 1, p, m, kb, hm, hp => by
    simp only [k38]
    by_cases h0 : m = 0
    · subst h0; simp
    · have hm0 : m.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
      rw [if_neg (by simpa using h0)]
      have e1 : (m - 1).toNat = m.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
      have e2 : (p + 1).toNat = p.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [k38_run cb n (p + 1) (m - 1) _ (by omega) (by omega), e1, e2]
      obtain ⟨k, hk⟩ : ∃ k, m.toNat = k + 1 := ⟨m.toNat - 1, by omega⟩
      rw [hk, List.range_succ_eq_map]
      simp [bpush, bget, Nat.add_assoc, Nat.add_comm 1]

theorem u38_run {nms : List Name} (s : Buf) (hs : s.length < 2 ^ 64) : ∀ (n : Nat) (l c : UInt64) (ub : Buf)
    (us : List Level), LsIn nms s l.toNat us → c.toNat ≤ n →
    ∃ pre, u38 n s l c ub = ub ++ pre ∧ LvL nms s pre (us.take c.toNat)
  | 0, l, c, ub, us, hl, hc => by
    have : c.toNat = 0 := by omega
    exact ⟨[], by simp [u38], by rw [this]; exact .nil⟩
  | n + 1, l, c, ub, us, hl, hc => by
    simp only [u38]
    by_cases h0 : c = 0
    · subst h0; exact ⟨[], by simp, by simp; exact .nil⟩
    · have hc0 : c.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by rw [h]; rfl))
      rw [if_neg (by simpa using h0)]
      have r := rdx hl.2 hs
      cases hl.1 with
      | nil h9 =>
        rw [if_neg (by intro h; have := congrArg UInt64.toNat (beq_iff_eq.mp h); rw [r.1, h9] at this; simp at this)]
        exact ⟨[], by simp, by simp; exact .nil⟩
      | @cons _ u us' h10 hlt hu hlt2 hrest =>
        rw [if_pos (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [r.1, h10]; rfl)))]
        have e1 : (c - 1).toNat = c.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
        have hl' : LsIn nms s (bget s (3 * l + 2)).toNat us' := ⟨by rw [r.2.2]; exact hrest, by rw [r.2.2]; have := hl.2; omega⟩
        obtain ⟨pre, h1, h2⟩ := u38_run s hs n _ (c - 1) (bpush ub (bget s (3 * l + 1))) us' hl' (by omega)
        refine ⟨bget s (3 * l + 1) :: pre, by rw [h1]; simp [bpush], ?_⟩
        obtain ⟨k, hk⟩ : ∃ k, c.toNat = k + 1 := ⟨c.toNat - 1, by omega⟩
        rw [hk, List.take_succ_cons]
        rw [e1, hk] at h2
        exact .cons ⟨by rw [r.2.1]; exact hu, by rw [r.2.1]; have := hl.2; omega⟩ (by simpa using h2)

/-! ## `find?` and `constTyAt` -/

/-- **`f38` is `find?`**: 0 iff the name is absent (or not visible); otherwise a record encoding the constant -/
theorem f38_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb i : UInt64}
    {F : Name → Option ConstantInfo} {n : Name} (hE : EnvRel nms lits s cb et vb.toNat F) (hn : nms[i.toNat]? = some n) :
    match F n with
    | none => f38 et cb vb i = 0
    | some ci => (f38 et cb vb i).toNat ≠ 0 ∧ HdAt nms lits s cb (f38 et cb vb i).toNat ci := by
  have hf := f38_eq (vb := vb) (i := i) hE.le hE.lc hE.eb
  have := hE.ok i.toNat n hn
  split at this
  · rw [this] at hf; exact UInt64.toNat_inj.mp hf
  · obtain ⟨o, h1, h2⟩ := this
    rw [h1] at hf; simp only [Option.getD_some] at hf
    rw [hf]; refine ⟨?_, h2⟩
    unfold Look at h1; split at h1
    · rename_i hc; simp at h1; omega
    · simp at h1

/-- **the shared tail `i39`**: the level copies and `x37` on node `x`, for a record with level params `lps` -/
theorem i39_ok {nms : List Name} {lits : List Literal} {s cb ht : Buf} {o cp na l x : UInt64} {NN : Nat}
    {lps : List Name} {us : List Level} {E : Expr} {R : Buf × Buf × UInt64 × UInt64}
    (hlc : cb.length < 2 ^ 63) (hbd : o.toNat + 4 + lps.length ≤ cb.length)
    (hnp : w cb (o.toNat + 2) = lps.length)
    (hlp : ∀ j, j < lps.length → nms[w cb (o.toNat + 3 + j)]? = lps[j]?)
    (hI : Inj nms) (hN : nms.length < 2 ^ 64) (hA : AJ cp NN s ht na) (hl : LsIn nms s l.toNat us)
    (hx : ExIn nms lits s x.toNat E) (h : i39 cb o s ht na cp l x = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (E.instantiateLevelParams lps us) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  unfold i39 at h
  dsimp only at h
  have e2 : (o + 2).toNat = o.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  have hm : (bget cb (o + 2)).toNat = lps.length := by rw [← hnp]; simp [bget, w, e2]
  generalize hmv : bget cb (o + 2) = m at h hm
  split at h
  · rename_i hm32
    have hm32' : lps.length < 4294967296 := by rw [← hm]; simpa [UInt64.lt_iff_toNat_lt] using hm32
    generalize hu : u38 4294967296 s l m bnew = ub at h
    obtain ⟨pre, hpre, hLv⟩ := u38_run s hs 4294967296 l m bnew us hl (by omega)
    rw [hu] at hpre; simp [bnew] at hpre; subst hpre
    have hj := hLv.len; rw [List.length_take] at hj
    have e3 : (o + 3).toNat = o.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
    have hbs : (bsize ub).toNat = ub.length := by simp [bsize]; omega
    generalize hk : k38 4294967296 cb (o + 3) (bsize ub) bnew = kb at h
    have hkb := k38_run cb 4294967296 (o + 3) (bsize ub) bnew (by omega) (by omega)
    rw [hk, hbs, e3] at hkb; simp [bnew] at hkb
    have hKU : KU nms s kb ub (lps.take ub.length) (us.take m.toNat) := by
      refine ⟨⟨by rw [hkb]; simp; omega, fun j hj' => ?_⟩, by rw [hkb]; simp, by rw [hLv.len]; simp; omega,
        hLv.get⟩
      have hjl : j < ub.length := by rw [hkb] at hj'; simpa using hj'
      have := hlp j (by omega)
      rw [List.getElem?_take_of_lt hjl, ← this, hkb]
      simp [List.getD_eq_getElem?_getD, hjl, w]
    have hkl : kb.length + 1 < 2 ^ 64 := by rw [hkb]; simp; omega
    obtain ⟨t, h1, h2, h3⟩ := x37_ok hI hkl hN hA hKU hx h hy
    refine ⟨t, h1, h2, ?_⟩
    rw [ilp_cong (go_take lps us ub.length m.toNat (by omega) (by omega)) E] at h3
    exact h3
  · subst h; exact absurd rfl hy

/-- `f38` found a record: the header facts `i39_ok` needs, in `UInt64` form -/
theorem f38_hd {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb i : UInt64}
    {F : Name → Option ConstantInfo} {n : Name} {ci : ConstantInfo} (hE : EnvRel nms lits s cb et vb.toNat F)
    (hn : nms[i.toNat]? = some n) (heq : F n = some ci) :
    (f38 et cb vb i).toNat ≠ 0 ∧ HdAt nms lits s cb (f38 et cb vb i).toNat ci := by
  have := f38_ok hE hn; rw [heq] at this; exact this

theorem f38_none {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb i : UInt64}
    {F : Name → Option ConstantInfo} {n : Name} (hE : EnvRel nms lits s cb et vb.toNat F)
    (hn : nms[i.toNat]? = some n) (heq : F n = none) : f38 et cb vb i = 0 := by
  have := f38_ok hE hn; rw [heq] at this; exact this

theorem rd_off {cb : Buf} {o : UInt64} {k : Nat} (h : o.toNat + k < 2 ^ 64) :
    (bget cb (o + UInt64.ofNat k)).toNat = w cb (o.toNat + k) := by
  have : (o + UInt64.ofNat k).toNat = o.toNat + k := by
    rw [UInt64.toNat_add]; simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
  simp [bget, w, this]

/-- **`g40` reads kind field `k`** -/
theorem g40_eq {cb : Buf} {o k : UInt64} {L : Nat} (hlc : cb.length < 2 ^ 63) (hbd : o.toNat + 4 + L ≤ cb.length)
    (hnp : w cb (o.toNat + 2) = L) (hk : k.toNat < 2 ^ 62) :
    (g40 cb o k).toNat = w cb (o.toNat + 4 + L + k.toNat) := by
  have h2 := rd_off (cb := cb) (o := o) (k := 2) (by omega)
  have h4 : (o + 4).toNat = o.toNat + 4 := by rw [UInt64.toNat_add]; simp; omega
  have : (o + 4 + bget cb (o + 2) + k).toNat = o.toNat + 4 + L + k.toNat := by
    have h2' : (bget cb (o + 2)).toNat = L := by rw [← hnp]; simpa using h2
    rw [UInt64.toNat_add, UInt64.toNat_add, h4, h2']; have := UInt64.toNat_lt (cb.getD (o.toNat + 2) 0); omega
  show (cb.getD (o + 4 + bget cb (o + 2) + k).toNat 0).toNat = _
  rw [this]; rfl

/-- **`c39` is `constTyAtM`'s value**: unless nk gives up, the name is found, the arena only grows, `AJ` is kept, and
the result node encodes the stored type with the level params instantiated (con-leche's `constTyAtM` returns
`Expr.instLevelParams cv.levelParams us cv.type`, equal to this by `instLevelParams_spec`). -/
theorem c39_ok {nms : List Name} {lits : List Literal} {s cb et ht : Buf} {vb cp na i l : UInt64} {NN : Nat}
    {F : Name → Option ConstantInfo} {n : Name} {us : List Level} {R : Buf × Buf × UInt64 × UInt64}
    (hE : EnvRel nms lits s cb et vb.toNat F) (hI : Inj nms) (hN : nms.length < 2 ^ 64) (hA : AJ cp NN s ht na)
    (hn : nms[i.toNat]? = some n) (hl : LsIn nms s l.toNat us) (h : c39 et cb vb s ht na cp i l = R)
    (hy : R.2.2.2 ≠ U) :
    ∃ ci t, F n = some ci ∧ R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us) := by
  unfold c39 at h
  dsimp only at h
  cases heq : F n with
  | none => rw [f38_none hE hn heq] at h; simp at h; subst h; exact absurd rfl hy
  | some ci =>
    obtain ⟨hf0, hd⟩ := f38_hd hE hn heq
    generalize hfo : f38 et cb vb i = f at h hf0 hd
    rw [if_neg (by intro h0; apply hf0; rw [beq_iff_eq.mp h0]; rfl)] at h
    have hlc := hE.lc; have hbd := hd.bd
    have hx : (bget cb (f + 3 + bget cb (f + 2))).toNat = w cb (f.toNat + 3 + ci.toConstantVal.levelParams.length) := by
      have h2 := rd_off (cb := cb) (o := f) (k := 2) (by omega)
      have h3 : (f + 3).toNat = f.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
      have : (f + 3 + bget cb (f + 2)).toNat = f.toNat + 3 + ci.toConstantVal.levelParams.length := by
        have h2' : (bget cb (f + 2)).toNat = ci.toConstantVal.levelParams.length := by rw [← hd.np]; simpa using h2
        rw [UInt64.toNat_add, h3, h2']; omega
      show (cb.getD (f + 3 + bget cb (f + 2)).toNat 0).toNat = _
      rw [this]; rfl
    have hty := hd.ty; rw [← hx] at hty
    obtain ⟨t, h1, h2, h3⟩ := i39_ok hlc hbd hd.np hd.lp hI hN hA hl hty h hy
    exact ⟨ci, t, rfl, h1, h2, h3⟩

theorem kind_of {cb : Buf} {f : UInt64} {ci : ConstantInfo} {c : Nat} (hk : w cb f.toNat = kindCode ci)
    (hc : c < 2 ^ 64) (h : (bget cb f == UInt64.ofNat c) = true) : kindCode ci = c := by
  have := congrArg UInt64.toNat (beq_iff_eq.mp h)
  rw [UInt64.toNat_ofNat_of_lt' hc] at this; rw [← hk]; exact this

/-- **`c40` is `constValAtM`'s value**: the name is a stored definition, and the result encodes its value with the
level params instantiated -/
theorem c40_ok {nms : List Name} {lits : List Literal} {s cb et ht : Buf} {vb cp na i l : UInt64} {NN : Nat}
    {F : Name → Option ConstantInfo} {n : Name} {us : List Level} {R : Buf × Buf × UInt64 × UInt64}
    (hE : EnvRel nms lits s cb et vb.toNat F) (hI : Inj nms) (hN : nms.length < 2 ^ 64) (hA : AJ cp NN s ht na)
    (hn : nms[i.toNat]? = some n) (hl : LsIn nms s l.toNat us) (h : c40 et cb vb s ht na cp i l = R)
    (hy : R.2.2.2 ≠ U) :
    ∃ cv v hh t, F n = some (.defnInfo cv v hh) ∧ R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (v.instantiateLevelParams cv.levelParams us) := by
  unfold c40 at h
  dsimp only at h
  cases heq : F n with
  | none => rw [f38_none hE hn heq] at h; simp at h; subst h; exact absurd rfl hy
  | some ci =>
    obtain ⟨hf0, hd⟩ := f38_hd hE hn heq
    generalize hfo : f38 et cb vb i = f at h hf0 hd
    rw [if_neg (by intro h0; apply hf0; rw [beq_iff_eq.mp h0]; rfl)] at h
    split at h
    · rename_i hk
      have hc := kind_of hd.kd (by decide) hk
      cases ci with
      | defnInfo cv v hh =>
        have hlc := hE.lc; have hbd := hd.bd
        have hg := g40_eq (k := 0) hlc hbd hd.np (by decide)
        have hv := hd.kf.1
        simp only [ConstantInfo.toConstantVal] at hg hv hbd
        rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero] at hg
        rw [← hg] at hv
        obtain ⟨t, h1, h2, h3⟩ := i39_ok hlc hbd hd.np hd.lp hI hN hA hl hv h hy
        exact ⟨cv, v, hh, t, rfl, h1, h2, h3⟩
      | _ => simp [kindCode] at hc
    · subst h; exact absurd rfl hy

/-- **`r41` is `rules.find?` by ctor** (ids are injective): a nonzero answer is the first matching rule's record -/
theorem r41_ok {nms : List Name} {lits : List Literal} {s cb : Buf} {j : UInt64} {jn : Name} (hI : Inj nms)
    (hj : nms[j.toNat]? = some jn) (hlc : cb.length < 2 ^ 63) :
    ∀ (rs : List RecRule) (n : Nat) (q c : UInt64), c.toNat = rs.length → rs.length ≤ n →
      q.toNat + 11 * rs.length ≤ cb.length → (∀ k (h : k < rs.length), RuleAt nms lits s cb (q.toNat + 11 * k) rs[k]) →
      r41 n cb q c j ≠ 0 →
      ∃ rl, rs.find? (fun r' => r'.ctor == jn) = some rl ∧ RuleAt nms lits s cb (r41 n cb q c j).toNat rl ∧
        (r41 n cb q c j).toNat + 11 ≤ cb.length
  | [], n, q, c, hc, _, _, _, h => by
    exfalso; apply h
    cases n with
    | zero => rfl
    | succ n => simp only [r41]; rw [if_pos (by simp; exact UInt64.toNat_inj.mp (by rw [hc]; rfl))]
  | rl :: rs, n, q, c, hc, hn, hq, hR, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hc0 : (c == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h0; rw [h0] at hc; simp at hc
    have r0 := hR 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at r0
    have hq0 : (bget cb q).toNat = w cb q.toNat := rfl
    by_cases hm : w cb q.toNat = j.toNat
    · have hb : (bget cb q == j) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [hq0, hm]))
      have hr : r41 (n + 1) cb q c j = q := by simp only [r41, hc0, hb]; rfl
      rw [hr]
      have : rl.ctor = jn := by have := r0.ct; rw [hm, hj] at this; exact (Option.some.inj this).symm
      refine ⟨rl, by simp [List.find?, this], r0, by simp at hq; omega⟩
    · have hb : (bget cb q == j) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h0; apply hm; rw [← hq0, h0]
      have hr : r41 (n + 1) cb q c j = r41 n cb (q + 11) (c - 1) j := by simp only [r41, hc0, hb]; rfl
      rw [hr] at h ⊢
      have hne : (rl.ctor == jn) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro he; apply hm
        exact hI _ _ _ r0.ct (by rw [hj, he])
      have hc' : c.toNat = rs.length + 1 := by simpa using hc
      have hq' : q.toNat + 11 * rs.length + 11 ≤ cb.length := by simp [Nat.mul_add] at hq; omega
      have e1 : (c - 1).toNat = rs.length := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
      have e2 : (q + 11).toNat = q.toNat + 11 := by
        rw [UInt64.toNat_add, show (11 : UInt64).toNat = 11 from rfl, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨r, h1, h2, h3⟩ := r41_ok hI hj hlc rs n (q + 11) (c - 1) e1 (by simp at hn; omega)
        (by rw [e2]; omega)
        (fun k hk => by
          have e : q.toNat + 11 + 11 * k = q.toNat + 11 * (k + 1) := by omega
          rw [e2, e]; have := hR (k + 1) (by simp; omega); simpa using this) h
      exact ⟨r, by simp [List.find?, hne, h1], h2, h3⟩

/-- **`c41` is `ruleRhsAtM`'s value**: the name is a stored recursor, its first rule for ctor `jn` is `rl`, and the
result encodes `rl.rhs` with the recursor's level params instantiated -/
theorem c41_ok {nms : List Name} {lits : List Literal} {s cb et ht : Buf} {vb cp na i j l : UInt64} {NN : Nat}
    {F : Name → Option ConstantInfo} {n jn : Name} {us : List Level} {R : Buf × Buf × UInt64 × UInt64}
    (hE : EnvRel nms lits s cb et vb.toNat F) (hI : Inj nms) (hN : nms.length < 2 ^ 64) (hA : AJ cp NN s ht na)
    (hn : nms[i.toNat]? = some n) (hj : nms[j.toNat]? = some jn) (hl : LsIn nms s l.toNat us)
    (h : c41 et cb vb s ht na cp i j l = R) (hy : R.2.2.2 ≠ U) :
    ∃ cv mI rP rules rl t, F n = some (.recInfo cv mI rP rules) ∧ rules.find? (fun r' => r'.ctor == jn) = some rl ∧
      R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (rl.rhs.instantiateLevelParams cv.levelParams us) := by
  unfold c41 at h
  dsimp only at h
  cases heq : F n with
  | none => rw [f38_none hE hn heq] at h; simp at h; subst h; exact absurd rfl hy
  | some ci =>
    obtain ⟨hf0, hd⟩ := f38_hd hE hn heq
    generalize hfo : f38 et cb vb i = f at h hf0 hd
    rw [if_neg (by intro h0; apply hf0; rw [beq_iff_eq.mp h0]; rfl)] at h
    split at h
    · rename_i hk
      have hc := kind_of hd.kd (by decide) hk
      cases ci with
      | recInfo cv mI rP rules =>
        have hlc := hE.lc; have hbd := hd.bd
        obtain ⟨_, _, hlen, hrb, hR⟩ := hd.kf
        simp only [ConstantInfo.toConstantVal] at hbd hlen hrb hR
        have hnp := hd.np; simp only [ConstantInfo.toConstantVal] at hnp
        have hg := g40_eq (k := 2) hlc hbd hnp (by decide)
        rw [show (2 : UInt64).toNat = 2 from rfl, hlen] at hg
        generalize hcv : g40 cb f 2 = c at h hg
        split at h
        · rename_i hc32
          have hc32' : rules.length < 4294967296 := by rw [← hg]; simpa [UInt64.lt_iff_toNat_lt] using hc32
          have e7 : (f + 7 + bget cb (f + 2)).toNat = f.toNat + 4 + cv.levelParams.length + 3 := by
            have h2 := rd_off (cb := cb) (o := f) (k := 2) (by omega)
            have h2' : (bget cb (f + 2)).toNat = cv.levelParams.length := by rw [← hnp]; simpa using h2
            have h7 : (f + 7).toNat = f.toNat + 7 := by rw [UInt64.toNat_add]; simp; omega
            rw [UInt64.toNat_add, h7, h2']; omega
          generalize hqv : r41 4294967296 cb (f + 7 + bget cb (f + 2)) c j = q at h
          split at h
          · subst h; exact absurd rfl hy
          · rename_i hq0
            have hq0' : q ≠ 0 := fun h0 => hq0 (by rw [h0]; rfl)
            rw [← hqv] at hq0'
            obtain ⟨rl, h1, h2, h3⟩ := r41_ok (lits := lits) (s := s) hI hj hlc rules 4294967296 _ c hg (by omega)
              (by rw [e7]; omega) (fun k hk => by rw [e7]; exact hR k hk) hq0'
            rw [hqv] at h2 h3
            have hx : (bget cb (q + 7)).toNat = w cb (q.toNat + 7) := rd_off (k := 7) (by omega)
            have hrh := h2.rh; rw [← hx] at hrh
            obtain ⟨t, g1, g2, g3⟩ := i39_ok hlc hbd hnp hd.lp hI hN hA hl hrh h hy
            exact ⟨cv, mI, rP, rules, rl, t, rfl, h1, g1, g2, g3⟩
        · subst h; exact absurd rfl hy
      | _ => simp [kindCode] at hc
    · subst h; exact absurd rfl hy

/-! ## Projection tables and the guards (slice 2b) -/

/-- `FEnv.findProj?`, over an abstract lookup -/
def findProjF (F : Name → Option ConstantInfo) (T : Name) (i : Nat) : Option ProjEntry :=
  match F (projTableName T) with
  | some (.projInfo tbl) => if i < tbl.numFields then some (tbl.entry i) else none
  | _ => none

theorem findProj_eq (fe : FEnv) (T : Name) (i : Nat) : fe.findProj? T i = findProjF fe.find? T i := rfl

theorem towerSlots_eq (fe : FEnv) (T : Name) (nF : Nat) :
    fe.towerSlotsAllF T nF = (List.range nF).all fun j => (findProjF fe.find? T j).isSome := rfl

/-- `pt` (by structure name id) encodes the projection tables of `F` -/
structure ProjRel (nms : List Name) (lits : List Literal) (s cb pt : Buf) (vb : Nat)
    (F : Name → Option ConstantInfo) : Prop where
  le : pt.length < 2 ^ 64
  eb : ∀ i, i < pt.length → w pt i < cb.length
  ok : ∀ i T, nms[i]? = some T →
    (Look pt cb vb i = none ∧ ∀ tbl, F (projTableName T) ≠ some (.projInfo tbl)) ∨
    ∃ o tbl, Look pt cb vb i = some o ∧ F (projTableName T) = some (.projInfo tbl) ∧
      HdAt nms lits s cb o (.projInfo tbl)

/-- the literal guards, as environment-level words -/
def natLitF (F : Name → Option ConstantInfo) : Bool :=
  natIndOk (F natName) && natZeroOk (F natZeroName) && natSuccOk (F natSuccName)

def strLitF (F : Name → Option ConstantInfo) : Bool :=
  natLitF F && stringTyOk (F stringName) && stringOfListTyOk (F stringOfListName) && listTyOk (F listName) &&
    listNilTyOk (F listNilName) && listConsTyOk (F listConsName) && charTyOk (F charName) &&
    charOfNatTyOk (F charOfNatName)

theorem natLit_eq (fe : FEnv) : natLitSupportedF fe = natLitF fe.find? := rfl
theorem strLit_eq (fe : FEnv) : strLitSupportedF fe = strLitF fe.find? := rfl

def GRel (gw : Buf) (F : Name → Option ConstantInfo) : Prop :=
  w gw 0 = b2n (natLitF F) ∧ w gw 1 = b2n (strLitF F)

theorem ProjRel.mono {nms : List Name} {lits : List Literal} {s cb pt : Buf} {vb : Nat}
    {F : Name → Option ConstantInfo} (h : ProjRel nms lits s cb pt vb F) (t : Buf) :
    ProjRel nms lits (s ++ t) cb pt vb F := by
  refine ⟨h.le, h.eb, fun i T hn => ?_⟩
  rcases h.ok i T hn with h1 | ⟨o, tbl, h1, h2, h3⟩
  · exact .inl h1
  · exact .inr ⟨o, tbl, h1, h2, h3.mono t⟩

theorem look_ne {et cb : Buf} {vb i o : Nat} (h : Look et cb vb i = some o) : o ≠ 0 := by
  unfold Look at h; split at h
  · rename_i hc; simp at h; omega
  · simp at h

/-- **`p42` is `findProj?`**: 0 iff there is no entry; else the projection-table record of `T`, with `i` in range -/
theorem p42_ok {nms : List Name} {lits : List Literal} {s cb pt : Buf} {vb t i : UInt64}
    {F : Name → Option ConstantInfo} {T : Name} (hP : ProjRel nms lits s cb pt vb.toNat F) (hlc : cb.length < 2 ^ 63)
    (hn : nms[t.toNat]? = some T) :
    (p42 pt cb vb t i = 0 ∧ findProjF F T i.toNat = none) ∨
    ∃ tbl, F (projTableName T) = some (.projInfo tbl) ∧ i.toNat < tbl.numFields ∧
      findProjF F T i.toNat = some (tbl.entry i.toNat) ∧ (p42 pt cb vb t i).toNat ≠ 0 ∧
      HdAt nms lits s cb (p42 pt cb vb t i).toNat (.projInfo tbl) := by
  have hf := f38_eq (vb := vb) (i := t) hP.le hlc hP.eb
  unfold p42; dsimp only
  generalize hfo : f38 pt cb vb t = f at hf
  rcases hP.ok t.toNat T hn with ⟨h1, h2⟩ | ⟨o, tbl, h1, h2, h3⟩
  · rw [h1] at hf
    have : f = 0 := UInt64.toNat_inj.mp hf
    refine .inl ⟨by rw [this]; rfl, ?_⟩
    unfold findProjF; split
    · rename_i tb heq; exact absurd heq (h2 tb)
    · rfl
  · rw [h1] at hf; simp only [Option.getD_some] at hf
    have hf0 : f ≠ 0 := fun h0 => look_ne h1 (by rw [← hf, h0]; rfl)
    rw [if_neg (by intro h0; exact hf0 (beq_iff_eq.mp h0))]
    have hbd := h3.bd; simp only [ConstantInfo.toConstantVal] at hbd
    have hnp := h3.np; simp only [ConstantInfo.toConstantVal] at hnp
    rw [← hf] at hbd hnp h3
    have hg := g40_eq (k := 2) hlc hbd hnp (by decide)
    obtain ⟨_, _, hnf, _⟩ := h3.kf
    simp only [ConstantInfo.toConstantVal] at hnf
    rw [show (2 : UInt64).toNat = 2 from rfl, hnf] at hg
    by_cases hi : i.toNat < tbl.numFields
    · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, hg]; exact hi)]
      refine .inr ⟨tbl, h2, hi, by simp [findProjF, h2, hi], fun h0 => hf0 (UInt64.toNat_inj.mp h0), h3⟩
    · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, hg]; exact hi)]
      exact .inl ⟨rfl, by simp [findProjF, h2, hi]⟩

/-- **`t44` is `towerSlotsAllF`** -/
theorem t44_ok {nms : List Name} {lits : List Literal} {s cb pt : Buf} {vb t nf : UInt64}
    {F : Name → Option ConstantInfo} {T : Name} (hP : ProjRel nms lits s cb pt vb.toNat F) (hlc : cb.length < 2 ^ 63)
    (hn : nms[t.toNat]? = some T) :
    (t44 pt cb vb t nf == 1) = (List.range nf.toNat).all fun j => (findProjF F T j).isSome := by
  have hall : ∀ m, ((List.range m).all fun j => (findProjF F T j).isSome) =
      (m == 0 || match F (projTableName T) with | some (.projInfo tbl) => decide (m ≤ tbl.numFields) | _ => false) := by
    intro m
    unfold findProjF
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq]
    split
    · rename_i tbl heq
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        by_cases h0 : m = 0
        · exact .inl h0
        · right; have := h (m - 1) (by omega); split at this <;> simp_all; omega
      · intro h j hj; rcases h with h | h
        · omega
        · rw [if_pos (by omega)]; rfl
    · constructor
      · intro h
        by_cases h0 : m = 0
        · exact .inl h0
        · have := h 0 (by omega); simp at this
      · intro h j hj; rcases h with h | h
        · omega
        · simp at h
  rw [hall]
  have hf := f38_eq (vb := vb) (i := t) hP.le hlc hP.eb
  unfold t44; dsimp only
  by_cases hz : nf = 0
  · subst hz; simp
  have hz' : nf.toNat ≠ 0 := fun h => hz (UInt64.toNat_inj.mp (by rw [h]; rfl))
  rw [if_neg (by simpa using hz)]
  simp only [show (nf.toNat == 0) = false from by simpa using hz', Bool.false_or]
  generalize hfo : f38 pt cb vb t = f at hf
  rcases hP.ok t.toNat T hn with ⟨h1, h2⟩ | ⟨o, tbl, h1, h2, h3⟩
  · rw [h1] at hf
    have : f = 0 := UInt64.toNat_inj.mp hf
    subst this; simp only [beq_self_eq_true, if_true]
    first
    | rfl
    | (split
       · rename_i tb heq; exact absurd heq (h2 tb)
       · rfl)
  · rw [h1] at hf; simp only [Option.getD_some] at hf
    have hf0 : f ≠ 0 := fun h0 => look_ne h1 (by rw [← hf, h0]; rfl)
    rw [if_neg (by intro h0; exact hf0 (beq_iff_eq.mp h0)), h2]
    have hbd := h3.bd; simp only [ConstantInfo.toConstantVal] at hbd
    have hnp := h3.np; simp only [ConstantInfo.toConstantVal] at hnp
    rw [← hf] at hbd hnp h3
    have hg := g40_eq (k := 2) hlc hbd hnp (by decide)
    obtain ⟨_, _, hnf, _⟩ := h3.kf
    simp only [ConstantInfo.toConstantVal] at hnf
    rw [show (2 : UInt64).toNat = 2 from rfl, hnf] at hg
    by_cases hi : tbl.numFields < nf.toNat
    · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, hg]; exact hi)]; simp; omega
    · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, hg]; exact hi)]; simp; omega

/-- **`n43` is `natOpStoredF`** -/
theorem n43_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb i : UInt64}
    {F : Name → Option ConstantInfo} {n : Name} (hE : EnvRel nms lits s cb et vb.toNat F)
    (hn : nms[i.toNat]? = some n) :
    (n43 et cb vb i == 1) = (match F n with | some (.defnInfo _ _ _) => true | _ => false) := by
  unfold n43; dsimp only
  cases heq : F n with
  | none => rw [f38_none hE hn heq]; rfl
  | some ci =>
    obtain ⟨hf0, hd⟩ := f38_hd hE hn heq
    generalize hfo : f38 et cb vb i = f at hf0 hd
    rw [if_neg (by intro h0; apply hf0; rw [beq_iff_eq.mp h0]; rfl)]
    have hk : (bget cb f).toNat = kindCode ci := hd.kd
    cases ci <;> simp only [kindCode] at hk <;>
      first
      | (rw [if_pos (by simp; exact UInt64.toNat_inj.mp (by rw [hk]; rfl))]; rfl)
      | (rw [if_neg (by intro h0; have := congrArg UInt64.toNat (beq_iff_eq.mp h0); rw [hk] at this; simp at this)]; rfl)

/-! ## Spines (slice 3) -/

/-- `xs` are expression nodes encoding `es`, pointwise -/
inductive ExL (nms : List Name) (lits : List Literal) (s : Buf) : Buf → List Expr → Prop
  | nil : ExL nms lits s [] []
  | cons {x : UInt64} {e : Expr} {xs : Buf} {es : List Expr} : ExIn nms lits s x.toNat e → ExL nms lits s xs es →
      ExL nms lits s (x :: xs) (e :: es)

theorem ExL.len {nms : List Name} {lits : List Literal} {s xs : Buf} {es : List Expr} (h : ExL nms lits s xs es) :
    xs.length = es.length := by
  induction h <;> simp_all

theorem ExL.get {nms : List Name} {lits : List Literal} {s xs : Buf} {es : List Expr} (h : ExL nms lits s xs es) :
    ∀ (m : Nat) (hm : m < es.length), ExIn nms lits s (xs.getD m 0).toNat es[m] := by
  induction h with
  | nil => intro m hm; simp at hm
  | cons hx _ ih =>
    intro m hm
    cases m with
    | zero => simpa using hx
    | succ m => simpa using ih m (by simp at hm; omega)

/-- the function child of an application node -/
theorem app_child {nms : List Name} {lits : List Literal} {s : Buf} {x : UInt64} {f a : Expr}
    (hx : ExIn nms lits s x.toNat (.app f a)) (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat f ∧ ExIn nms lits s (bget s (3 * x + 2)).toNat a := by
  have r := rdx hx.2 hs
  have h2 := hx.2
  generalize hk : x.toNat = k at hx h2 r
  obtain ⟨h1, _⟩ := hx
  cases h1 with
  | app _ hf ha ef ea => rw [r.2.1, r.2.2]; exact ⟨⟨ef, by omega⟩, ⟨ea, by omega⟩⟩

theorem tag_app {e : Expr} (h : tagX e = 11) : ∃ f a, e = .app f a := by
  cases e <;> simp [tagX] at h
  exact ⟨_, _, rfl⟩

theorem notapp_fn {e : Expr} (h : ¬ tagX e = 11) : e.getAppFn = e ∧ e.getAppArgs = [] := by
  cases e <;> simp [tagX] at h <;> simp [Expr.getAppFn, Expr.getAppArgs]

/-- **`h45` is `getAppFn`**; it gives up only when the spine is at least as long as the fuel -/
theorem h45_run {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length < 2 ^ 64) :
    ∀ (n : Nat) (x : UInt64) (e : Expr), ExIn nms lits s x.toNat e → h45 n s x ≠ U →
      e.getAppArgs.length < n ∧ ExIn nms lits s (h45 n s x).toNat e.getAppFn
  | 0, x, e, hx, h => absurd rfl h
  | n + 1, x, e, hx, h => by
    have ht := rdX_tag hx hs
    simp only [h45, ht] at h ⊢
    by_cases h11 : tagX e = 11
    · obtain ⟨f, a, rfl⟩ := tag_app h11
      simp only [tagX, beq_self_eq_true, if_true] at h ⊢
      obtain ⟨ih1, ih2⟩ := h45_run hs n _ f (app_child hx hs).1 h
      simp only [Expr.getAppFn, Expr.getAppArgs, List.length_append, List.length_singleton]
      exact ⟨by omega, ih2⟩
    · have hne : (tagX e == 11) = false := by simpa using h11
      simp only [hne, Bool.false_eq_true, if_false]
      rw [(notapp_fn h11).1, (notapp_fn h11).2]
      exact ⟨by simp, hx⟩

/-- **`a45` pushes `getAppArgs` reversed** (when the spine is shorter than the fuel) -/
theorem a45_run {nms : List Name} {lits : List Literal} {s : Buf} (hs : s.length < 2 ^ 64) :
    ∀ (n : Nat) (x : UInt64) (e : Expr) (ab : Buf), ExIn nms lits s x.toNat e → e.getAppArgs.length < n →
      ∃ ids, a45 n s x ab = ab ++ ids ∧ ExL nms lits s ids e.getAppArgs.reverse
  | 0, x, e, ab, hx, h => absurd h (by omega)
  | n + 1, x, e, ab, hx, h => by
    have ht := rdX_tag hx hs
    simp only [a45, ht]
    by_cases h11 : tagX e = 11
    · obtain ⟨f, a, rfl⟩ := tag_app h11
      simp only [tagX, beq_self_eq_true, if_true]
      have hc := app_child hx hs
      simp only [Expr.getAppArgs, List.length_append, List.length_singleton] at h
      obtain ⟨ids, h1, h2⟩ := a45_run hs n _ f (bpush ab (bget s (3 * x + 2))) hc.1 (by omega)
      refine ⟨bget s (3 * x + 2) :: ids, by rw [h1]; simp [bpush], ?_⟩
      simp only [Expr.getAppArgs, List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact .cons hc.2 h2
    · have hne : (tagX e == 11) = false := by simpa using h11
      simp only [hne, Bool.false_eq_true, if_false]
      rw [(notapp_fn h11).2]
      exact ⟨[], by simp, .nil⟩

/-- **`d46`, the head constant's record**: unless nk gives up, the spine fits the fuel, and the answer is `f38` of
the head's name id when the head is a constant, else 0 -/
theorem d46_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb x : UInt64} {e : Expr}
    (hs : s.length < 2 ^ 64) (hx : ExIn nms lits s x.toNat e) (h : d46 et cb vb s x ≠ U) :
    ∃ hd, h45 4294967296 s x = hd ∧ e.getAppArgs.length < 4294967296 ∧
      match e.getAppFn with
      | .const c us => nms[(bget s (3 * hd + 1)).toNat]? = some c ∧
          d46 et cb vb s x = f38 et cb vb (bget s (3 * hd + 1)) ∧ LsIn nms s (bget s (3 * hd + 2)).toNat us
      | _ => d46 et cb vb s x = 0 := by
  unfold d46 at h ⊢
  dsimp only at h ⊢
  generalize hh : h45 4294967296 s x = hd at h ⊢
  have hU : hd ≠ U := by intro h0; subst h0; exact h (by simp; rfl)
  rw [if_neg (by intro h0; exact hU (beq_iff_eq.mp h0))] at h ⊢
  obtain ⟨hlen, hfn⟩ := h45_run hs 4294967296 x e hx (by rw [hh]; exact hU)
  rw [hh] at hfn
  refine ⟨hd, rfl, hlen, ?_⟩
  have ht := rdX_tag hfn hs
  have r := rdx hfn.2 hs
  have hb := hfn.2
  generalize hg : e.getAppFn = g at hfn ht
  cases g with
  | const c us =>
    simp only [tagX] at ht
    rw [if_pos (by rw [ht]; rfl)]
    generalize hk : hd.toNat = k at hfn r hb
    obtain ⟨h1, _⟩ := hfn
    cases h1 with
    | const _ hc hlt hls => exact ⟨by rw [r.2.1]; exact hc, rfl, ⟨by rw [r.2.2]; exact hls, by rw [r.2.2]; omega⟩⟩
  | _ => simp only [tagX] at ht; rw [if_neg (by rw [ht]; decide)]

/-! ### StateC's head helpers, over an abstract lookup (each `rfl`-equal to con-leche's at `fe.find?`) -/

def isCtorAppF (F : Name → Option ConstantInfo) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const cn _ => match F cn with | some (.ctorInfo _ _ _) => true | _ => false
  | _ => false

def headHintF (F : Name → Option ConstantInfo) (e : Expr) : ReducibilityHint :=
  match e.getAppFn with
  | .const nm _ => match F nm with | some (.defnInfo _ _ hint) => hint | _ => .opaque
  | _ => .opaque

def unfoldableHeadF (F : Name → Option ConstantInfo) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const nm us => match F nm with | some (.defnInfo cv _ _) => us.length == cv.levelParams.length | _ => false
  | _ => false

def etaCtorShapeF (F : Name → Option ConstantInfo) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => match F c with | some (.ctorInfo _ cnP cnF) => e.getAppArgs.length == cnP + cnF | _ => false
  | _ => false

theorem isCtorApp_eq (fe : FEnv) (e : Expr) : Cached.isCtorAppC fe e = isCtorAppF fe.find? e := rfl
theorem headHint_eq (fe : FEnv) (e : Expr) : Cached.headHintC fe e = headHintF fe.find? e := rfl
theorem unfoldableHead_eq (fe : FEnv) (e : Expr) : Cached.unfoldableHeadC fe e = unfoldableHeadF fe.find? e := rfl
theorem etaCtorShape_eq (fe : FEnv) (e : Expr) : Cached.etaCtorShapeC fe e = etaCtorShapeF fe.find? e := rfl

/-- the record found for the head, in the shape the four helpers need -/
theorem head_rec {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb x : UInt64} {e : Expr}
    {F : Name → Option ConstantInfo} (hE : EnvRel nms lits s cb et vb.toNat F) (hs : s.length < 2 ^ 64)
    (hx : ExIn nms lits s x.toNat e) (h : d46 et cb vb s x ≠ U) :
    ∃ hd, h45 4294967296 s x = hd ∧ e.getAppArgs.length < 4294967296 ∧
      ((d46 et cb vb s x = 0 ∧ ∀ c us, e.getAppFn = .const c us → F c = none) ∨
       ∃ c us ci, e.getAppFn = .const c us ∧ F c = some ci ∧ (d46 et cb vb s x).toNat ≠ 0 ∧
         HdAt nms lits s cb (d46 et cb vb s x).toNat ci ∧ LsIn nms s (bget s (3 * hd + 2)).toNat us) := by
  obtain ⟨hd, h1, h2, h3⟩ := d46_ok (cb := cb) (et := et) (vb := vb) hs hx h
  refine ⟨hd, h1, h2, ?_⟩
  generalize hg : e.getAppFn = g at h3
  cases g with
  | const c us =>
    obtain ⟨hc, hdv, hls⟩ := h3
    cases heq : F c with
    | none =>
      left; refine ⟨by rw [hdv]; exact f38_none hE hc heq, fun c' us' hh => ?_⟩
      cases hh; exact heq
    | some ci =>
      obtain ⟨hf0, hd'⟩ := f38_hd hE hc heq
      right; exact ⟨c, us, ci, rfl, heq, by rw [hdv]; exact hf0, by rw [hdv]; exact hd', hls⟩
  | _ => left; exact ⟨h3, fun c us hh => by cases hh⟩

theorem kind_t {cb : Buf} {f : UInt64} {ci : ConstantInfo} {c : UInt64} (hk : w cb f.toNat = kindCode ci)
    (h : kindCode ci = c.toNat) : (bget cb f == c) = true :=
  beq_iff_eq.mpr (UInt64.toNat_inj.mp (by rw [← h]; exact hk))

theorem kind_f {cb : Buf} {f : UInt64} {ci : ConstantInfo} {c : UInt64} (hk : w cb f.toNat = kindCode ci)
    (h : kindCode ci ≠ c.toNat) : ¬ (bget cb f == c) = true := by
  intro h0; apply h; rw [← hk]; show (bget cb f).toNat = c.toNat; rw [beq_iff_eq.mp h0]

theorem kind_ne {cb : Buf} {f : UInt64} {ci : ConstantInfo} {c : Nat} (hk : w cb f.toNat = kindCode ci)
    (hc : c < 2 ^ 64) (h : kindCode ci ≠ c) : (bget cb f == UInt64.ofNat c) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; intro h0
  apply h; rw [← hk]; show (bget cb f).toNat = c; rw [h0, UInt64.toNat_ofNat_of_lt' hc]

/-- **`i46` is `isCtorAppC`** -/
theorem i46_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb x : UInt64} {e : Expr}
    {F : Name → Option ConstantInfo} (hE : EnvRel nms lits s cb et vb.toNat F) (hs : s.length < 2 ^ 64)
    (hx : ExIn nms lits s x.toNat e) (h : i46 et cb vb s x ≠ U) : (i46 et cb vb s x == 1) = isCtorAppF F e := by
  unfold i46 at h ⊢; dsimp only at h ⊢
  have hd : d46 et cb vb s x ≠ U := by intro h0; rw [h0] at h; exact h rfl
  rw [if_neg (by intro h0; exact hd (beq_iff_eq.mp h0))]
  obtain ⟨_, _, _, (⟨h0, hn⟩ | ⟨c, us, ci, hg, hF, hf0, hr, _⟩)⟩ := head_rec hE hs hx hd
  · rw [h0]; simp only [beq_self_eq_true, ite_true]; unfold isCtorAppF
    split
    · rename_i c us hg; rw [hn c us hg]; rfl
    · rfl
  · rw [if_neg (by intro h0; exact hf0 (by rw [beq_iff_eq.mp h0]; rfl))]
    unfold isCtorAppF; rw [hg]; simp only [hF]
    cases ci with
    | ctorInfo => rw [if_pos (kind_t (c := 4) hr.kd rfl)]; rfl
    | _ => rw [if_neg (kind_f (c := 4) hr.kd (by simp [kindCode]))]; rfl

/-- **`k46` is `headHintC`'s code** -/
theorem k46_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb x : UInt64} {e : Expr}
    {F : Name → Option ConstantInfo} (hE : EnvRel nms lits s cb et vb.toNat F) (hs : s.length < 2 ^ 64)
    (hx : ExIn nms lits s x.toNat e) (h : k46 et cb vb s x ≠ U) : (k46 et cb vb s x).toNat = hintC (headHintF F e) := by
  unfold k46 at h ⊢; dsimp only at h ⊢
  have hd : d46 et cb vb s x ≠ U := by intro h0; rw [h0] at h; exact h rfl
  rw [if_neg (by intro h0; exact hd (beq_iff_eq.mp h0))]
  obtain ⟨_, _, _, (⟨h0, hn⟩ | ⟨c, us, ci, hg, hF, hf0, hr, _⟩)⟩ := head_rec hE hs hx hd
  · rw [h0]; simp only [beq_self_eq_true, ite_true]; unfold headHintF
    split
    · rename_i c us hg; rw [hn c us hg]; rfl
    · rfl
  · rw [if_neg (by intro h0; exact hf0 (by rw [beq_iff_eq.mp h0]; rfl))]
    unfold headHintF; rw [hg]; simp only [hF]
    cases ci with
    | defnInfo cv v hh =>
      rw [if_pos (kind_t (c := 1) hr.kd rfl)]
      have hbd := hr.bd; have hnp := hr.np
      simp only [ConstantInfo.toConstantVal] at hbd hnp
      have hg1 := g40_eq (k := 1) hE.lc hbd hnp (by decide)
      rw [hg1]; exact hr.kf.2.1
    | _ => rw [if_neg (kind_f (c := 1) hr.kd (by simp [kindCode]))]; rfl

/-- **`u46` is `unfoldableHeadC`** -/
theorem u46_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb x : UInt64} {e : Expr}
    {F : Name → Option ConstantInfo} (hE : EnvRel nms lits s cb et vb.toNat F) (hs : s.length < 2 ^ 64)
    (hx : ExIn nms lits s x.toNat e) (h : u46 et cb vb s x ≠ U) : (u46 et cb vb s x == 1) = unfoldableHeadF F e := by
  unfold u46 at h ⊢; dsimp only at h ⊢
  have hd : d46 et cb vb s x ≠ U := by intro h0; rw [h0] at h; exact h rfl
  rw [if_neg (by intro h0; exact hd (beq_iff_eq.mp h0))] at h ⊢
  obtain ⟨hdn, hh, _, (⟨h0, hn⟩ | ⟨c, us, ci, hg, hF, hf0, hr, hls⟩)⟩ := head_rec hE hs hx hd
  · rw [h0]; simp only [beq_self_eq_true, ite_true]; unfold unfoldableHeadF
    split
    · rename_i c us hg; rw [hn c us hg]; rfl
    · rfl
  · rw [if_neg (by intro h0; exact hf0 (by rw [beq_iff_eq.mp h0]; rfl))] at h ⊢
    unfold unfoldableHeadF; rw [hg]; simp only [hF]
    cases ci with
    | defnInfo cv v hh' =>
      rw [if_pos (kind_t (c := 1) hr.kd rfl)] at h ⊢
      have hbd := hr.bd; have hnp := hr.np
      simp only [ConstantInfo.toConstantVal] at hbd hnp
      have hlc := hE.lc
      generalize ho : d46 et cb vb s x = o at hbd hnp hf0 hr h
      have hm : (bget cb (o + 2)).toNat = cv.levelParams.length := by
        rw [← hnp]; simpa using rd_off (cb := cb) (o := o) (k := 2) (by omega)
      generalize hmv : bget cb (o + 2) = m at h hm ⊢
      split
      · rename_i hm32
        have hm' : cv.levelParams.length < 4294967295 := by rw [← hm]; simpa [UInt64.lt_iff_toNat_lt] using hm32
        rw [hh]
        obtain ⟨pre, hpre, hLv⟩ := u38_run (nms := nms) s hs 4294967296 (bget s (3 * hdn + 2)) 4294967295 bnew us hls
          (by decide)
        rw [hpre, show bnew ++ pre = pre from rfl]
        have hl := hLv.len; rw [List.length_take, show (4294967295 : UInt64).toNat = 4294967295 from rfl] at hl
        have hb : (bsize pre).toNat = pre.length := by simp [bsize]; omega
        have hbe : (bsize pre == m) = (us.length == cv.levelParams.length) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          constructor
          · intro h1; have := congrArg UInt64.toNat h1; rw [hb, hm, hl] at this; omega
          · intro h1; apply UInt64.toNat_inj.mp; rw [hb, hm, hl]; omega
        simp only [hbe]; cases (us.length == cv.levelParams.length) <;> rfl
      · rename_i hc; simp [hc] at h; exact absurd rfl h
    | _ => rw [if_neg (kind_f (c := 1) hr.kd (by simp [kindCode]))]; rfl

/-- **`e46` is `etaCtorShapeC`** -/
theorem e46_ok {nms : List Name} {lits : List Literal} {s cb et : Buf} {vb x : UInt64} {e : Expr}
    {F : Name → Option ConstantInfo} (hE : EnvRel nms lits s cb et vb.toNat F) (hs : s.length < 2 ^ 64)
    (hx : ExIn nms lits s x.toNat e) (h : e46 et cb vb s x ≠ U) : (e46 et cb vb s x == 1) = etaCtorShapeF F e := by
  unfold e46 at h ⊢; dsimp only at h ⊢
  have hd : d46 et cb vb s x ≠ U := by intro h0; rw [h0] at h; exact h rfl
  rw [if_neg (by intro h0; exact hd (beq_iff_eq.mp h0))] at h ⊢
  obtain ⟨hdn, hh, hlen, (⟨h0, hn⟩ | ⟨c, us, ci, hg, hF, hf0, hr, hls⟩)⟩ := head_rec hE hs hx hd
  · rw [h0]; simp only [beq_self_eq_true, ite_true]; unfold etaCtorShapeF
    split
    · rename_i c us hg; rw [hn c us hg]; rfl
    · rfl
  · rw [if_neg (by intro h0; exact hf0 (by rw [beq_iff_eq.mp h0]; rfl))] at h ⊢
    unfold etaCtorShapeF; rw [hg]; simp only [hF]
    cases ci with
    | ctorInfo cv cnP cnF =>
      rw [if_pos (kind_t (c := 4) hr.kd rfl)] at h ⊢
      have hbd := hr.bd; have hnp := hr.np
      simp only [ConstantInfo.toConstantVal] at hbd hnp
      have g0 := g40_eq (k := 0) hE.lc hbd hnp (by decide)
      have g1 := g40_eq (k := 1) hE.lc hbd hnp (by decide)
      have k0 := hr.kf.1; have k1 := hr.kf.2
      simp only [ConstantInfo.toConstantVal] at k0 k1
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.add_zero, k0] at g0
      rw [show (1 : UInt64).toNat = 1 from rfl, k1] at g1
      generalize hnp' : g40 cb (d46 et cb vb s x) 0 = np at h g0 ⊢
      generalize hnf' : g40 cb (d46 et cb vb s x) 1 = nf at h g1 ⊢
      split
      · rename_i hp; split
        · rename_i hq
          have hp' : cnP < 4294967296 := by rw [← g0]; simpa [UInt64.lt_iff_toNat_lt] using hp
          have hq' : cnF < 4294967296 := by rw [← g1]; simpa [UInt64.lt_iff_toNat_lt] using hq
          obtain ⟨ids, h1, h2⟩ := a45_run (nms := nms) (lits := lits) hs 4294967296 x e bnew hx hlen
          rw [h1, show bnew ++ ids = ids from rfl]
          have hl := h2.len; rw [List.length_reverse] at hl
          have hb : (bsize ids).toNat = ids.length := by simp [bsize]; omega
          have hsum : (np + nf).toNat = cnP + cnF := by rw [UInt64.toNat_add, g0, g1]; simp; omega
          have hbe : (bsize ids == np + nf) = (e.getAppArgs.length == cnP + cnF) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
            constructor
            · intro h1; have := congrArg UInt64.toNat h1; rw [hb, hsum, hl] at this; exact this
            · intro h1; apply UInt64.toNat_inj.mp; rw [hb, hsum, hl, h1]
          simp only [hbe]; cases (e.getAppArgs.length == cnP + cnF) <;> rfl
        · rename_i hq; simp [hp, hq] at h; exact absurd rfl h
      · rename_i hp; simp [hp] at h; exact absurd rfl h
    | _ => rw [if_neg (kind_f (c := 4) hr.kd (by simp [kindCode]))]; rfl

/-- `c39_ok` in the form `constTyAtM` computes (`Expr.instLevelParams`, the cached walk) -/
theorem c39_ok' {nms : List Name} {lits : List Literal} {s cb et ht : Buf} {vb cp na i l : UInt64} {NN : Nat}
    {F : Name → Option ConstantInfo} {n : Name} {us : List Level} {R : Buf × Buf × UInt64 × UInt64}
    (hE : EnvRel nms lits s cb et vb.toNat F) (hI : Inj nms) (hN : nms.length < 2 ^ 64) (hA : AJ cp NN s ht na)
    (hn : nms[i.toNat]? = some n) (hl : LsIn nms s l.toNat us) (h : c39 et cb vb s ht na cp i l = R)
    (hy : R.2.2.2 ≠ U) :
    ∃ ci t, F n = some ci ∧ R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (Expr.instLevelParams ci.toConstantVal.levelParams us ci.toConstantVal.type) := by
  obtain ⟨ci, t, h1, h2, h3, h4⟩ := c39_ok hE hI hN hA hn hl h hy
  exact ⟨ci, t, h1, h2, h3, by rw [Expr.instLevelParams_spec]; exact h4⟩

end Depfree
