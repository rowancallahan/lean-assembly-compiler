/- **The nano native x86-64 compiler on Kraken's x86-64 model, with no premise left**: `C_correct_nanoX86` /
`C_runs_nanoX86` (XTop.lean) with the Kraken block facts `x86Sem` (KSem.lean), in the repo's `CompileCorrectLoaded` /
`CompileRunsLoaded` shape (Spec/Loader.lean) on `Proven.Top.x86K` (the PROPOSED Spec file Spec/X86/Kraken.lean). -/
import X86K.XTop
import X86K.KSem
import X86K.M1Prog
import Nano.Main.HaltFrame
import Nano.Main.NeverFull
set_option autoImplicit false
namespace X86K
open Proven.Top Proven.Top.Alloc NanoMain

/-- no code byte at the pc: no step -/
theorem x86K_halts : HaltsAbsent x86K := by
  intro s _ _ _ h
  apply halt
  cases hc : s.code (UInt64.ofBitVec s.core.pc.toBitVec) with
  | none => rfl
  | some y =>
    have : (x86K.observe s).memory (x86K.observe s).programCounter = some y := by
      show (match s.code (UInt64.ofBitVec s.core.pc.toBitVec) with | some b => some b | none => _) = _
      rw [hc]
    rw [this] at h; cases h

/-- **the nano native x86-64 compiler is correct on Kraken** -/
theorem C_correct_release_x86K : CompileCorrectLoaded x86K X86Executable X86Writable compileNanoX86 := by
  intro α β program compiled f eI eO a s call h1 h2 h3 hl h4 h5
  obtain ⟨fs, hr, hpc, hst, hrd, hlen, hfr, hk, hc⟩ :=
    C_correct_nanoX86 x86Sem (by decide) program compiled f eI eO a s call h1 h2 h3 hl h4 h5
  exact ⟨fs, hr, hpc, hst, hrd, hlen, hfr, hk, hc, halted_of x86K_halts h3 h4 hpc hfr hc⟩

/-- **the nano native x86-64 compiler runs correctly on Kraken, with any work block** -/
theorem C_runs_release_x86K : CompileRunsLoaded x86K X86Executable X86Writable compileNanoX86 := by
  intro α β program compiled f eI eO a s call h1 h2 h3 hl h4
  obtain ⟨fs, hr, hpc, hfr, hoom, hk, hc⟩ :=
    C_runs_nanoX86 x86Sem (by decide) program compiled f eI eO a s call h1 h2 h3 hl h4
  exact ⟨fs, hr, hpc, hfr, hoom, hk, hc, halted_of x86K_halts h3 h4 hpc hfr hc⟩

/-- **every run of the native code on Kraken** (the generic `C_outcome_g`): a clean stop with status −1 or −2, or the
output -/
theorem C_outcome_release_x86K :
    CompileOutcome x86K (fun s call code _ => LoaderMaps X86Executable X86Writable s call code) compileNanoX86 :=
  C_outcome_g (xLaws x86Sem) x86K_halts genNanoX86 genOKG_x86 (by decide)

/-- **with enough work memory no list is ever full** (the generic `never_full_g`) -/
theorem never_full_x86K : NeverFull x86K (fun s call code _ => LoaderMaps X86Executable X86Writable s call code) compileNanoX86 :=
  never_full_g (xLaws x86Sem) genNanoX86 genOKG_x86 (by decide)

end X86K
