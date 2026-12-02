/- Bridge.Gen.ProgAll: `progOnlyB` (GenOkF's program-only conjuncts) for EVERY program the front end accepts. -/
import Bridge.Gen.XshProg
import Bridge.Gen.MainSig
import Bridge.Gen.KProg
import Bridge.Gen.DefTab
import Bridge.Gen.NamesOk
import Bridge.Gen.AllEqsOk
import Bridge.Gen.PreThmsOk
import Bridge.Gen.HeadsSc

namespace Bridge.Gen.ProgAll
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- the names `emitXs` accepts: distinct and not reserved (hence dot-free) -/
theorem emitXs_names {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    (o.map (·.1)).Nodup ∧ ∀ e ∈ o, reserved e.1 = false := by
  obtain ⟨_t0, _ts, _toks, ds, as, _h1, _h0, _h2, _hpd, _hn, _he, hnd, hres, _⟩ := emitXs_inv h
  exact ⟨hnd, hres⟩

theorem nodot_of_reserved {s : String} (h : reserved s = false) : '.' ∉ s.toList := by
  intro hd
  simp only [reserved, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact h.1 '.' hd (by decide)

theorem sigOf_reserved {o : List (String × X × X)} (hr : ∀ e ∈ o, reserved e.1 = false) {n : String}
    (hn : reserved n = true) : sigOf o n = none := by
  unfold sigOf
  cases hl : o.lookup n with
  | none => rfl
  | some p =>
    have := hr _ (Bridge.GenCases.lookup_mem hl)
    simp only at this; rw [hn] at this; cases this

theorem sig_res {o : List (String × X × X)} (hr : ∀ e ∈ o, reserved e.1 = false) :
    sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none :=
  ⟨sigOf_reserved hr (by decide), sigOf_reserved hr (by decide)⟩

/-- `emitXs` names satisfy `NamesOk` -/
theorem namesOk_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) : Gen.NamesOk o := by
  obtain ⟨hnd, hres⟩ := emitXs_names h
  refine Gen.namesOkL_plain hnd (fun a ha => ?_) (fun a ha => nodot_of_reserved ?_) <;>
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact hres e he

open Bridge.Gen.InferN in
/-- **`progOnlyB` from `NamesOk`**, the main's signature, the reserved-name signatures, `progOkB` and `sigFlatB` -/
theorem progOnly_names {kf : Nat} {o : List (String × X × X)} (hN : Gen.NamesOk o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) (hsr : sigOf o "Prod.casesOn" = none ∧ sigOf o "ite" = none)
    (hprog : Gen.progOkB kf o = true) (hflB : GenMain.sigFlatB o = true) :
    ∃ K, Gen.progOnlyB K kf o = true := by
  obtain ⟨hnd, hinj, hA, -⟩ := hN.parts
  have hdef := Gen.defTab_names (kf := kf) hN (fun p hp => by rw [hmain] at hp; cases hp; rfl)
  have hsig := GenMain.sigFlat_of hflB
  have hph := Gen.progHeads_sc kf o
  have hK := Gen.fragTab_aux (kf := kf) hnd hinj hA
  have hent : ∀ e ∈ o, Gen.entryOkB (sigOf o) kf e = true := by
    unfold Gen.progOkB at hprog
    simp only [Bool.and_eq_true] at hprog
    exact List.all_eq_true.1 hprog.1.1.1
  have hE : ∀ t ∈ Gen.fragThms kf o, ThmE (Gen.progHeadsF kf o) t := by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact thmsAll_ok _ t ht
    · obtain ⟨e, he, ht'⟩ := List.mem_flatMap.1 ht
      obtain ⟨n, ty, v⟩ := e
      have hl : o.lookup n = some (ty, v) := GenNorm.lookup_of_nodup hnd he
      have hsn : sigOf o n = sigTy ty := by unfold sigOf; rw [hl]; rfl
      exact defEqs_all_ok hdef hsr hsig hph hsn (hent _ he)
        (fun t' ht'' m hd hh => hK t' (List.mem_flatMap.2 ⟨_, he, ht''⟩) m hd hh) t ht'
  obtain ⟨K0, hK0⟩ := uniformK _ hE
  refine ⟨K0, ?_⟩
  have hkb : Gen.kbOkB (fragTab (Gen.progHeadsF kf o)) (Gen.fragThms kf o) = true := by
    unfold Gen.fragThms
    have h1 := thmsAll_kb (fragTab (Gen.progHeadsF kf o))
    have h2 := Gen.kbOk_all (kf := kf) hnd hinj hA
    unfold Gen.kbOkB at h1 h2 ⊢
    rw [List.all_append, h1, h2]; rfl
  unfold Gen.progOnlyB
  rw [hprog, hflB, hkb, List.all_eq_true.2 fun t ht => hK0 K0 (Nat.le_refl _) t ht]; rfl

/-- **`progOnlyB` for every program the front end accepts** (with the main `m : List UInt8 → List UInt8`):
GenOkF's program-only conjuncts hold at some fuels, so they are never run per program. -/
theorem progOnly_all {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o)
    (hmain : sigOf o "m" = some ([.ls], .ls)) : ∃ K kf, Gen.progOnlyB K kf o = true := by
  obtain ⟨kf, hprog, hflB⟩ := progOk_emitXs h hmain
  obtain ⟨K, hK⟩ := progOnly_names (namesOk_emitXs h) hmain (sig_res (emitXs_names h).2) hprog hflB
  exact ⟨K, kf, hK⟩

open Bridge.Gen.InferN in
/-- the same without the `hmain` hypothesis: `emitXs` itself checks the main's signature -/
theorem progOnly_all' {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ K kf, Gen.progOnlyB K kf o = true :=
  progOnly_all h (Bridge.Gen.MainSig.emitXs_main h)

/-- CLOSE-B's `Close.builtins` (Close/Rename.lean), the 30 fragment names a program def may not shadow -/
def builtinsL : List String :=
  ["OfNat.ofNat", "UInt64", "Nat", "ite", "Prod.mk", "Prod.casesOn", "Nat.casesOn", "List.nil", "Eq", "BEq.beq",
   "LT.lt", "rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush", "HAdd.hAdd", "HSub.hSub",
   "HMul.hMul", "HAnd.hAnd", "HOr.hOr", "HShiftLeft.hShiftLeft", "HShiftRight.hShiftRight", "HXor.hXor",
   "HDiv.hDiv", "HMod.hMod"]

theorem builtins_reserved : builtinsL.all (fun n => reserved n) = true := by decide

theorem not_builtin {n : String} (h : reserved n = false) : n ∉ builtinsL := fun hn => by
  have := List.all_eq_true.1 builtins_reserved n hn
  rw [h] at this; cases this

/-- CLOSE-B's `ProgCkN` names conjunct: `(renDom o).all (∉ builtins)`, with `renDom o = (o.map (·.1)).filter (· != "m")` -/
theorem emitXs_renDom {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ((o.map (·.1)).filter (· != "m")).all (fun n => !builtinsL.contains n) = true := by
  obtain ⟨-, hres⟩ := emitXs_names h
  refine List.all_eq_true.2 fun n hn => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hn).1
  simp [List.contains_iff_mem, not_builtin (hres e he)]

end Bridge.Gen.ProgAll
