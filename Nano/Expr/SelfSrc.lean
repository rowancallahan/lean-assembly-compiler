/- Nano/Expr/SelfSrc: **C's own text, machine-independent** (no RISC-V model imported, so the ARM packages can use it).
`hsrc_CE` is SelfC's `hsrc_C` again (C's text `SrcGen.X0` lexes, desugars to itself and parses to the certified AST
`Cert.PC.all`, whose numerals pass NumSpec), kept here because SelfC imports the RISC-V top. With `Cert.sem_C` (the AST
means `mC`) and `C_expr`, on any machine with `CompileCorrect` / `CompileCorrectLoaded`: C's compiled code writes `mC a`
and `mC a` is the value `Ev` of the Expr nano emits for C (`self_expr`, `self_expr_loaded`). -/
import Nano.Expr.MachExpr
import Nano.Expr.CExpr
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.MainTokWF
import Nano.Lexer.DsTok
namespace ExprSpec
open NanoMain ParSpec Proven.Top Proven.Top.Alloc






end ExprSpec
