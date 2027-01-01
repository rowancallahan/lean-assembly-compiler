/- TRIAL: `nat` mode's form of `CodeComputesLoaded` (ProofLemmas.lean); as NatLemmas' `codeComputes`. Nothing here is trusted. -/
import IntLemmas
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc
namespace NatTrial
theorem codeComputesLoaded {src o} {f : List UInt8 → List UInt8} (hev : ∀ input, PEv (progOf o) [.l input] mainX (.l (f input)))
    (he : emitXs src = .ok o) : Trial.CodeComputesLoaded src f := by
  intro _ _ _ _ H compiled input s call ⟨hc, hcap, hbig, hst, hload, hmem, hfit⟩
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hst.inputSmall (by decide)
  obtain ⟨p, ds, st, dm, hp, hemit, hnd, -, hm, hmn, hmp, hmr⟩ := emitXs_slice he
  rcases hs : Sem κC p input with e | out
  · cases e
    · exact absurd hs (hcap p hp)
    · exact absurd hs (sem_not_stuck hp κC input)
    · exact absurd ⟨κC, hs⟩ (noBig_of hbig p hp)
  · cases sem_eq he hev hin hp hs
    exact entrySrc_loaded H he hc hin hcap (noBig_of hbig) (eval_emit hemit hnd hin hm hmn hmp hmr hs) hst hload hfit hmem
end NatTrial
