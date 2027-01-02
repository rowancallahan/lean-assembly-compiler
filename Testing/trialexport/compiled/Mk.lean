/- TRIAL: Mk.lean TEXT NAME: runs the stages of nano's compile function on TEXT and writes NAME.lean: each result, and the theorem that the stage gives it, up
to `T.compiled`. Nothing here is trusted: the kernel checks NAME.lean. code.sh writes the first lines: the import, and `tgt` (CE.riscv, CE.arm or CE.x86). -/
open C
def main (as : List String) : IO Unit := do
  let nm := as[1]!; let x := (← IO.FS.readBinFile as[0]!).toList
  let a := C.s10 x; let b := C.t10 a; let c := PT.toL (PT.y16 (PT.ofL b)); let d := C.u10 c; let e := C.o41 d
  let (x2, _) := g53 e; let (r1, o) := g39 16777216 x2 CE.r0 (g34 bnew g_999) bnew bnew bnew; let w := tgt.trans o
  let D (n t v : String) := s!"def {n} : List {t} := {v}\n"
  let T (n s : String) := s!"theorem {n} : {s} := by decide +kernel\n"
  IO.FS.writeFile (nm ++ ".lean") <| s!"import {as[2]!}\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\nnamespace T\nopen NanoMain Proven.Top Proven.Top.Alloc\n"
    ++ D "x" "UInt8" (toString x) ++ D "a" "UInt64" (toString a) ++ D "b" "UInt64" (toString b) ++ D "c" "UInt64" (toString c) ++ D "d" "UInt64" (toString d) ++ D "e" "UInt64" (toString e)
    ++ D "x2" "UInt64" (toString x2) ++ D "r1" "UInt64" (toString r1) ++ D "o" "UInt64" (toString o) ++ D "w" "UInt64" (toString w) ++ D "code" "UInt8" (toString (tgt.out w))
    ++ T "hl" "C.l10 x = 1" ++ T "h1" "C.s10 x = a" ++ T "h2" "C.t10 a = b" ++ T "h3" "(PT.toL (PT.ofL b) = b) ∧ (PT.toL (PT.y16 (PT.ofL b)) = c)" ++ T "h4" "C.u10 c = d" ++ T "h5" "C.o41 d = e"
    ++ T "h6" "C.g53 e = (x2, 1)" ++ T "h7" "C.g39 16777216 x2 CE.r0 (C.g34 bnew C.g_999) bnew bnew bnew = (r1, o)"
    ++ T "h8" "((bget e 0 == 2) = true) ∧ (¬ 2147483647 < bsize e) ∧ ((bget r1 4 == 1) = false) ∧ (¬ 16777215 < bsize o) ∧ (¬ 262143 < bsize o) ∧ (o.length < 16777216)"
    ++ String.join (tgt.hyps.map fun (n, s) => T n s) ++ T "h10" "(code ≠ []) ∧ (x.length ≤ 2 ^ 20)"
    ++ s!"/-- **the bytes `code` are what nano's compile function returns for the text `x`** -/\ntheorem compiled : {tgt.comp} (SrcC.mk x) = some ⟨code, 1, fun inp => [.alloc (spaceC x inp)]⟩ :=\n  {tgt.thm}\nend T\n"
