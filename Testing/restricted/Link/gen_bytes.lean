/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Writes Link/Bytes.lean: the states of the code generator every `step` steps.
Run: lake -f lakefile-link.toml env lean --run Link/gen_bytes.lean -/
import Link.Cert.PC
import Link.BytesStep
open C Link ParSpec

def lit (l : List UInt64) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"

def main : IO Unit := do
  let step := 25
  let x := serialize BoxCert.PC.all
  let u := g_999
  let (x2, w) := g53 x
  unless x2 == x && w != 0 do throw (IO.userError "width pass")
  let r := g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) u
  let mut s : GS := ⟨r, g34 bnew u, bnew, bnew, bnew⟩
  let mut out := "/- Made by Link/gen_bytes.lean. Do not edit. -/\nimport Link.Cert.PC\nimport Link.BytesStep\nimport Restricted.KernelBoot\n\nset_option maxRecDepth 1000000\n\nnamespace Link\nopen C Restricted.Kernel\n\ndef ast : Buf := ParSpec.serialize BoxCert.PC.all\n"
  let st (i : Nat) (s : GS) := s!"def s{i} : GS := ⟨{lit s.r},\n  {lit s.o},\n  {lit s.k},\n  {lit s.t},\n  {lit s.f}⟩\n"
  out := out ++ st 0 s
  let mut i := 0
  while g55 x s.r s.o != 1 do
    s := gIter x step s
    out := out ++ st (i+1) s ++ s!"theorem c{i} : gIter ast {step} s{i} = s{i+1} := by decide +kernel\n"
    i := i + 1
    unless i < 400 do throw (IO.userError "too long")
  let (r1, o) := g56 s.r s.o s.t
  out := out ++ s!"def words : Buf := {lit o}\ntheorem chunks : {i} = {i} := rfl\n"
  out := out ++ s!"theorem done : (g55 ast s{i}.r s{i}.o == 1) = true := by decide +kernel\n"
  out := out ++ s!"theorem ending : g56 s{i}.r s{i}.o s{i}.t = ({lit r1}, words) := by decide +kernel\n"
  out := out ++ s!"theorem no_error : ¬ (bget {lit r1} 4 == 1) = true := by decide +kernel\n"
  out := out ++ "theorem width : g53 ast = (ast, " ++ toString w ++ ") := by decide +kernel\n"
  out := out ++ s!"theorem start : s0 = ⟨g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 (g83 bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) g_999,\n  g34 bnew g_999, bnew, bnew, bnew⟩ := by decide +kernel\n"
  out := out ++ s!"theorem run : g39 16777216 ast s0.r s0.o s0.k s0.t s0.f = ({lit r1}, words) := by\n"
  out := out ++ s!"  rw [show 16777216 = {16777216 - 1 - i * step} + 1 + {i * step} from rfl, g39_iter]\n"
  let adds := ", ".intercalate ((List.range i).map (fun j => s!"c{j}"))
  out := out ++ s!"  have all : gIter ast {i*step} s0 = s{i} := by\n    simp only [show {i * step} = " ++ " + ".intercalate (List.replicate i (toString step)) ++ s!" from rfl, gIter_add, {adds}]\n"
  out := out ++ s!"  rw [all, g39_done _ _ _ done, ending]\nend Link\n"
  IO.FS.writeFile "Link/Bytes.lean" out
  IO.println s!"chunks {i} words {o.length}"
