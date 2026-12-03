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

/-- the record header at offset `o` of `cb` encodes `ci` (kind, level params, type) -/
structure HdAt (nms : List Name) (lits : List Literal) (s cb : Buf) (o : Nat) (ci : ConstantInfo) : Prop where
  kd : w cb o = kindCode ci
  np : w cb (o + 2) = ci.toConstantVal.levelParams.length
  lp : ∀ j, j < ci.toConstantVal.levelParams.length → nms[w cb (o + 3 + j)]? = ci.toConstantVal.levelParams[j]?
  ty : ExIn nms lits s (w cb (o + 3 + ci.toConstantVal.levelParams.length)) ci.toConstantVal.type
  bd : o + 4 + ci.toConstantVal.levelParams.length ≤ cb.length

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
  ⟨h.kd, h.np, h.lp, h.ty.mono t, h.bd⟩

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
  have hf := f38_ok hE hn
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  unfold c39 at h
  dsimp only at h
  generalize hfo : f38 et cb vb i = f at h hf
  split at hf
  · rename_i heq; subst hf; simp at h; subst h; exact absurd rfl hy
  · rename_i ci heq
    obtain ⟨hf0, hd⟩ := hf
    refine ⟨ci, ?_⟩
    rw [if_neg (by intro h0; apply hf0; rw [beq_iff_eq.mp h0]; rfl)] at h
    generalize hL : ci.toConstantVal.levelParams = lps at hd
    have hbd := hd.bd; have hlc := hE.lc
    rw [hL] at hbd
    have e2 : (f + 2).toNat = f.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
    have hm : (bget cb (f + 2)).toNat = lps.length := by
      have := hd.np; rw [hL] at this; rw [← this]; simp [bget, w, e2]
    generalize hmv : bget cb (f + 2) = m at h hm
    split at h
    · rename_i hm32
      have hm32' : lps.length < 4294967296 := by rw [← hm]; simpa [UInt64.lt_iff_toNat_lt] using hm32
      generalize hu : u38 4294967296 s l m bnew = ub at h
      obtain ⟨pre, hpre, hLv⟩ := u38_run s hs 4294967296 l m bnew us hl (by omega)
      rw [hu] at hpre; simp [bnew] at hpre; subst hpre
      have hj := hLv.len; rw [List.length_take] at hj
      have e3 : (f + 3).toNat = f.toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
      have hbs : (bsize ub).toNat = ub.length := by simp [bsize]; omega
      generalize hk : k38 4294967296 cb (f + 3) (bsize ub) bnew = kb at h
      have hkb := k38_run cb 4294967296 (f + 3) (bsize ub) bnew (by omega) (by omega)
      rw [hk, hbs, e3] at hkb; simp [bnew] at hkb
      have hx : (bget cb (f + 3 + m)).toNat = w cb (f.toNat + 3 + lps.length) := by
        have : (f + 3 + m).toNat = f.toNat + 3 + lps.length := by
          rw [UInt64.toNat_add, e3, hm]; simp; omega
        simp [bget, w, this]
      have hty := hd.ty; rw [hL] at hty; rw [← hx] at hty
      have hKU : KU nms s kb ub (lps.take ub.length) (us.take m.toNat) := by
        refine ⟨⟨by rw [hkb]; simp; omega, fun j hj' => ?_⟩, by rw [hkb]; simp, by rw [hLv.len]; simp; omega,
          hLv.get⟩
        have hjl : j < ub.length := by rw [hkb] at hj'; simpa using hj'
        have := hd.lp j (by rw [hL]; omega)
        rw [hL] at this
        rw [List.getElem?_take_of_lt hjl, ← this, hkb]
        simp [List.getD_eq_getElem?_getD, hjl, w]
      have hkl : kb.length + 1 < 2 ^ 64 := by rw [hkb]; simp; omega
      obtain ⟨t, h1, h2, h3⟩ := x37_ok hI hkl hN hA hKU hty h hy
      refine ⟨t, heq, h1, h2, ?_⟩
      rw [ilp_cong (go_take lps us ub.length m.toNat (by omega) (by omega)) ci.toConstantVal.type] at h3
      exact h3
    · subst h; exact absurd rfl hy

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
