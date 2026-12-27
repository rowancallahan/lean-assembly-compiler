import Nano.Main.SemDefs
import CE
open C
def main (as : List String) : IO Unit := do
  let nm := as[1]!
  let x := (← IO.FS.readBinFile as[0]!).toList
  let a := C.s10 x; let b := C.t10 a; let c := PT.toL (PT.y16 (PT.ofL b)); let d := C.u10 c; let e := C.o41 d
  let (x2, _) := g53 e; let (r1, o) := g39 16777216 x2 CE.r0 (g34 bnew) bnew bnew bnew; let g := g41 x e
  IO.FS.writeBinFile (nm ++ ".codebytes") ⟨g.toArray⟩
  let D (n t v : String) := s!"def {n} : List {t} := {v}\n"
  let T (n s : String) := s!"theorem {n} : {s} := by decide +kernel\n"
  IO.FS.writeFile (nm ++ "C.lean") <| "import CE\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\nnamespace T\nopen NanoMain Proven.Top Proven.Top.Alloc\n"
    ++ D "x" "UInt8" (toString x) ++ D "a" "UInt64" (toString a) ++ D "b" "UInt64" (toString b) ++ D "c" "UInt64" (toString c) ++ D "d" "UInt64" (toString d) ++ D "e" "UInt64" (toString e)
    ++ D "x2" "UInt64" (toString x2) ++ D "r1" "UInt64" (toString r1) ++ D "o" "UInt64" (toString o) ++ D "code" "UInt8" (toString g)
    ++ T "hl" "C.l10 x = 1" ++ T "h1" "C.s10 x = a" ++ T "h2" "C.t10 a = b" ++ T "h3" "(PT.toL (PT.ofL b) = b) ∧ (PT.toL (PT.y16 (PT.ofL b)) = c)" ++ T "h4" "C.u10 c = d" ++ T "h5" "C.o41 d = e"
    ++ T "h6" "C.g53 e = (x2, 1)" ++ T "h7" "C.g39 16777216 x2 CE.r0 (C.g34 bnew) bnew bnew bnew = (r1, o)"
    ++ T "h8" "((bget e 0 == 2) = true) ∧ (¬ 2147483647 < bsize e) ∧ ((bget r1 4 == 1) = false) ∧ (¬ 16777215 < bsize o) ∧ (¬ 262143 < bsize o) ∧ (o.length < 16777216)"
    ++ T "h9" "o.flatMap CE.le4 = code" ++ T "h10" "(code ≠ []) ∧ (x.length ≤ 2 ^ 20)"
    ++ "/-- **the bytes `code` are what nano's compile function returns for the text `x`** -/\ntheorem compiled : compileC (SrcC.mk x) = some ⟨code, 1, fun inp => [.alloc (spaceC x inp)]⟩ :=\n  CE.compiled hl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10\n#print axioms compiled\nend T\n"
