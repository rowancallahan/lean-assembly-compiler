/- **The nano native x86-64 compiler on Kraken's x86-64 model, with no premise left**: `C_correct_nanoX86` /
`C_runs_nanoX86` (XTop.lean) with the Kraken block facts `x86Sem` (KSem.lean), in the repo's `CompileCorrectLoaded` /
`CompileRunsLoaded` shape (Spec/Loader.lean) on `Proven.Top.x86K` (the PROPOSED Spec file Spec/X86/Kraken.lean). -/
import X86K.XTop
import X86K.XMasked
import Nano.Main.NeverFull
set_option autoImplicit false
namespace X86K
open Proven.Top Proven.Top.Alloc NanoMain JT

/-- **the nano native x86-64 compiler is correct on Kraken** -/
theorem C_correct_release_x86K : CompileCorrectLoaded x86K X86Executable X86Writable compileNanoX86 :=
  loaded_of_masked (M := x86K) (by decide) fun _ _ => C_correct_nanoX86 (maskedX86 x86SemI) (Nat.le_refl (2 ^ 31))

/-- **the nano native x86-64 compiler runs correctly on Kraken, with any work block** -/
theorem C_runs_release_x86K : CompileRunsLoaded x86K X86Executable X86Writable compileNanoX86 :=
  runs_loaded_of_masked (M := x86K) (by decide) fun _ _ => C_runs_nanoX86 (maskedX86 x86SemI) (Nat.le_refl (2 ^ 31))

/-- **every run of the native code on Kraken** (the generic `C_outcome_g`): a clean stop with status −12 or −105, or the
output -/
theorem C_outcome_release_x86K :
    CompileOutcome x86K (fun s call code _ => LoaderMaps X86Executable X86Writable s call code) compileNanoX86 :=
  outcome_of_masked (ldM := fun ret b => PermLoader (M := masked x86K ret b) X86Executable (notAt ret X86Writable)) (by decide) (fun sc hl _ => loader_masked sc hl) fun _ _ =>
    C_outcome_g (xLaws (maskedX86 x86SemI)) masked_stops genNanoX86 genOKG_x86 (Nat.le_refl (2 ^ 31))

/-- **too little work memory, or output that does not fit its block: reported, and the block is left alone** (Spec's `CompileReportsLoaded`) -/
theorem C_reports_release_x86K : CompileReportsLoaded x86K X86Executable X86Writable compileNanoX86 := reports_loaded_of_outcome C_outcome_release_x86K

/-- **with enough work memory no list is ever full** (the generic `never_full_g`) -/
theorem never_full_x86K : NeverFull x86K (fun s call code _ => LoaderMaps X86Executable X86Writable s call code) compileNanoX86 :=
  never_full_g (xLaws x86Sem) genNanoX86 genOKG_x86 (by decide)

end X86K
