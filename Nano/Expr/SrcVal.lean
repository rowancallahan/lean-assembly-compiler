/- Nano/Expr/SrcVal: the kernel check that C's own text has no comparison as a value (`ValSpec.noVal`: comparisons occur only in the conditions of `if`), so that the
stage `ValSpec.vals` leaves it unchanged.  Apart from SrcFacts, whose checks need 12 GB in one process. -/
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.ValSpec
namespace SrcFacts
set_option maxRecDepth 200000 in
theorem noVal : ValSpec.noVal (SrcGen.W0.length + 1) SrcGen.W0 [0] 0 = true := by decide +kernel
end SrcFacts
