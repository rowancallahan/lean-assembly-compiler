/- Nano/Main/SelfCK: the kernel checks on C's own text that `SelfC` uses (no `match`, no `let x := []`, word count,
numerals) and `hsrc_C` (C's text lexes, desugars to itself and parses to `Cert.PC.all`). Split from SelfC so that these
`decide +kernel` checks do not wait for the RISC-V chain (SelfLink): they need only the text and the specs. -/
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.MainTokWF
import Nano.Lexer.DsTok
import Nano.Lexer.DsSpec
import Nano.Parser.NumSpec
namespace NanoMain
open ParSpec

set_option maxRecDepth 200000 in
/-- C's own text has no `match` (checked by the kernel on its token list) -/
theorem noMatch_C : DsSpec.matchTok ∉ SrcGen.T0 := by decide +kernel

set_option maxRecDepth 200000 in
/-- C's own text has no `let x := []` (checked by the kernel on its token words) -/
theorem noNil_C : DsSpec.noNilLet (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem len_C : SrcGen.W0.length < 2 ^ 24 := by decide +kernel

set_option maxRecDepth 200000 in
/-- C's numerals mean what Lean's mean (NumSpec, checked by the kernel on its AST) -/
theorem num_C : NumSpec.numOkP Cert.PC.all = true := by decide +kernel

/-- C's text means its certified AST: it lexes, its words desugar to themselves (no `match`), and they parse -/
theorem hsrc_C : ∃ ts, DsSpec.LexesD SrcGen.X0 ts ∧ ParsesProgram ts Cert.PC.all ∧ NumSpec.numOkP Cert.PC.all := by
  obtain ⟨hl, hp⟩ := SrcGen.link_pc
  have ht := tokL_of_tokens (lexes_tokWF hl) SrcGen.tk0
  exact ⟨_, ⟨_, hl, DsSpec.ds_id ht noMatch_C len_C noNil_C⟩, hp, num_C⟩

end NanoMain
