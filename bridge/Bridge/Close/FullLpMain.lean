/- Bridge.Close.FullLpMain (PROGCK-ALT-C): the loop slice of FullOk for every accepted program, and hence
`SufOften` (ProgCk's `allSuf` at arbitrarily large fuels) with no hypothesis. -/
import Bridge.Close.FullLpAll2
import Bridge.Close.FullLpSelf
import Bridge.Close.FullLpKS
import Bridge.Close.FullOkMain
import Bridge.Close.LoopSuf
import Bridge.Close.ProgCkSuf

namespace Bridge.Close
open ExprSpec

/-- **FullOk's loop slice** for every `emitXs`-accepted program -/
theorem lpSlice_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    Ev2 fun K kf => LpOk K kf (renameProg o) :=
  lpOk_emitXs2 h
    (let ⟨kf0, hk⟩ := Gen.ProgMono.emitXs_ren_prog_ge h; ⟨kf0, fun kf hkf => (hk kf hkf).1⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hc => lpCtx_self hc) (fun _ _ _ _ _ _ _ _ _ _ hc => lp_hkS hc)

/-- **`allSuf` at arbitrarily large fuels** for every `emitXs`-accepted program -/
theorem sufOften_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    SufOften o := by
  obtain ⟨kf0, hev⟩ := fullOkEv_emitXs h (lpSlice_emitXs h)
  intro kf1
  refine ⟨max kf0 kf1, Nat.le_max_right _ _, fun K1 => ?_⟩
  obtain ⟨K0, hK⟩ := hev (max kf0 kf1) (Nat.le_max_left _ _)
  refine ⟨max K0 K1, Nat.le_max_right _ _, ?_⟩
  obtain ⟨hk, hl⟩ := hK _ (Nat.le_max_left _ _)
  refine allSuf_emitXs_full h _ _ hk (fun nS rest res z s iz isu sAux hint hx => ?_) (Gen.Calls.emitXs_FL h)
  obtain ⟨l1, l2, he⟩ := List.append_of_mem hx
  exact (hl _ l2 ⟨l1, he.symm⟩).1

/-- **`ProgCkE`** at some fuels for every `emitXs`-accepted program -/
theorem progCkE_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ K kf, ProgCkE K kf o = true :=
  progCkE_of_suf h (sufOften_emitXs h)

end Bridge.Close

#print axioms Bridge.Close.progCkE_emitXs
