/- Bridge.Close.ItClosed (T7): the closedness side conditions of `itB` / `iteThms_step` hold for EVERY shape. -/
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- every constant satisfies `P` (mirrors `noC`) -/
def allCE (P : Name → Bool) : Expr → Bool
  | .const m _ => P m
  | .app f a => allCE P f && allCE P a
  | .lam t b _ => allCE P t && allCE P b
  | .forallE t b _ => allCE P t && allCE P b
  | .proj _ _ e => allCE P e
  | .lit (.strVal _) => false
  | .letE _ _ _ => false
  | _ => true

/-- a name of the form `ite_*.<suffix>` for one of the six `ite` record prefixes -/
def itPre : Name → Bool
  | .str (.str .anonymous p) _ => ["ite_lt", "cond_t", "cond_f", "ite_ltN", "ite_beq", "ite_beqN"].contains p
  | _ => false

theorem noC_of_allC {n : Name} (hn : itPre n = true) :
    ∀ e : Expr, allCE (fun m => !itPre m) e = true → noC n e = true
  | .const m _, h => by
    simp only [allCE, Bool.not_eq_true'] at h
    simp only [noC, bne_iff_ne, ne_eq]
    rintro rfl; rw [hn] at h; cases h
  | .app f a, h => by
    simp only [allCE, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC hn f h.1, noC_of_allC hn a h.2⟩
  | .lam t b _, h => by
    simp only [allCE, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC hn t h.1, noC_of_allC hn b h.2⟩
  | .forallE t b _, h => by
    simp only [allCE, Bool.and_eq_true] at h
    simp only [noC, Bool.and_eq_true]; exact ⟨noC_of_allC hn t h.1, noC_of_allC hn b h.2⟩
  | .proj _ _ e, h => by simp only [allCE] at h; simp only [noC]; exact noC_of_allC hn e h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit (.natVal _), _ => by simp [noC]
  | .lit (.strVal _), h => by simp [allCE] at h
  | .letE _ _ _, h => by simp [allCE] at h

theorem fragEqs_noC (n : Name) (hn : itPre n = true) : ∀ q ∈ Gen.fragEqs, noC n q.1 = true := by
  intro q hq
  apply noC_of_allC hn
  simp only [Gen.fragEqs, GenTabs.eqsG, NanoLDen.eqs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl)
  all_goals decide +kernel

theorem trS_cl : ∀ s : Sh, ecl (trS s) = true
  | .uw | .nt | .bf | .ls => by simp [trS, shTy, U, tr, ecl, trLevel, lcl]
  | .p a b => by
    have ha := trS_cl a
    have hb := trS_cl b
    simp only [trS] at ha hb
    simp [trS, shTy, ExprSpec.apps, tr, ecl, trLevel, lcl, ha, hb]

theorem trS_wfk : ∀ (s : Sh) (k : Nat), EngineLam.wfk k (trS s) = true
  | .uw, _ | .nt, _ | .bf, _ | .ls, _ => by simp [trS, shTy, U, tr, EngineLam.wfk]
  | .p a b, k => by
    have ha := trS_wfk a k
    have hb := trS_wfk b k
    simp only [trS] at ha hb
    simp [trS, shTy, ExprSpec.apps, tr, EngineLam.wfk, ha, hb]

open Bridge.Real.NanoLDen in
open Bridge.Real.NanoDen in
open Bridge.Real.Tiny in
theorem iteThms_cl (s : Sh) : ∀ t ∈ iteThms s, EngineLam.wfk 0 t.stmt = true ∧ ecl t.stmt = true := by
  have h1 := trS_cl s
  have h2 := trS_wfk s
  intro t ht
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, Thm.stmt]
    generalize trS s = T at h1 h2
    simp [piV, piN, nev, iteTC, condTC, eqE, eqBC, instBC, beqUC, instBU, beqNatC, deqUC, deqNC, natBeqC, ltNC, decNC,
      Engine.apps, EngineLam.wfk, ecl, lcl, h1, h2, ltC, decC, bleC, natModC, litC, u64ofC, boolC, boolTy, u64C, ofNatNatC, natC, big, ofNatC, AddOne.L1, natName, nm]

theorem itRecs_ok (s : Sh) : (iteRecs s).all (fun p => p.1 != falseName && p.1 != eqName &&
    EngineLam.wfk 0 p.2 && ecl p.2 && Gen.fragEqs.all fun q => noC p.1 q.1) = true := by
  have hf : ∀ n, itPre n = true → Gen.fragEqs.all (fun q => noC n q.1) = true := fun n hn => by
    simpa using fragEqs_noC n hn
  simp only [iteRecs, List.all_eq_true, List.mem_map]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, b⟩ := iteThms_cl s t ht
  have hn : ∃ p, itPre (t.n) = true ∧ t.n = .str (.str .anonymous p) (shN s) := by
    simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨p, hp, hq⟩ := hn
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, a, b, hf _ hp, and_true]
  rw [hq]; simp [falseName, eqName]

theorem itRecs_nodup (s : Sh) : decide ((iteRecs s).map (·.1)).Nodup = true := by
  simp [iteRecs, iteThms, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, nm]

end Bridge.Close
