#!/usr/bin/env python3
"""proto_spec.py OUTDIR FILE.lean ... : PROTOTYPE of two wider list-parameter rules (LIST_PARAM.md §4); evidence only,
nothing here is proved or built by lake. Writes OUTDIR/ParSpecB.lean = Nano/Parser/ParSpec.lean with `pDef` taking the
initial `used` flag of `stateKinds` / `bindSlots`, and runs it on the files (source -> Lex2Spec -> DsSpec.ds -> parse):
  orig  today's rule (flag false: the first lone `List UInt8` parameter is the input)
  B     ordered choice: today's rule, and if the def does not parse, all its `List UInt8` parameters are buffers
  A     token criterion: buffers iff the def's tokens contain `put p`, p = the first lone `List UInt8` parameter
        (binder name, or the zero-arm pattern name of a fuel loop)
  sameB / sameA: a program today's rule accepts parses to the same words under B / A.
Needs lean on PATH (~/.elan/bin). Prepend Nano/Lib/Math.lean yourself for `-- lib: math` programs."""
import os, subprocess, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
out = os.path.abspath(sys.argv[1]); files = [os.path.abspath(f) for f in sys.argv[2:]]
C = os.path.join(out, 'c')
t = open(os.path.join(ROOT, 'Nano/Parser/ParSpec.lean')).read()
t = t[:t.index('/-! ### accepted programs')]
t = t.replace('import Nano.Lexer.Lex2Spec', 'import Nano.Lexer.Lex2Spec\nimport Nano.Lexer.DsSpec')
a = t.index('def pDef (fuel : Nat) (defs : List DefI) :'); b = t.index('def isMain')
body = t[a:b]
body = body.replace('def pDef (fuel : Nat) (defs : List DefI) :', 'def pDef (u0 : Bool) (fuel : Nat) (defs : List DefI) :')
assert body.count('stateKinds false sts') == 1 and body.count('bindSlots 0 false groups') == 1
body = body.replace('stateKinds false sts', 'stateKinds u0 sts').replace('bindSlots 0 false groups', 'bindSlots 0 u0 groups')
NEW = """/-- tokens of this def: up to the next `def` -/
def defToks : List Tok → List Tok
  | [] => []
  | .k 1 :: _ => []
  | t :: r => t :: defToks r
def putOcc (n : List Nat) : List Tok → Bool
  | .k 42 :: .id a :: r => a == n || putOcc n (.id a :: r)
  | _ :: r => putOcc n r
  | [] => false
/-- design A: name of the first lone `List UInt8` parameter (binder form / zero-arm pattern of a loop) -/
def firstLst (fuel : Nat) : List Tok → Option (List Nat)
  | .k 1 :: .id _ :: .k 8 :: .k 35 :: .k 17 :: r =>
    (pArrows fuel r).bind fun (tys, r1) =>
      let sts := tys.dropLast
      match sts.findIdx? (fun t => match t with | .lst => true | _ => false), r1 with
      | some i, .k 18 :: .num 0 :: r2 => (armPat 0 r2).bind fun (zn, _) => zn[i]?
      | _, _ => none
  | .k 1 :: .id _ :: ts =>
    (pBinders fuel true ts).bind fun (groups, _) =>
      (groups.find? fun g => match g.2 with | .lst => true | _ => false).bind fun g =>
        if g.1.length == 1 then g.1.head? else none
  | _ => none
def critA (fuel : Nat) (ts : List Tok) : Bool :=
  match firstLst fuel ts with
  | some n => putOcc n (defToks (ts.drop 1))
  | none => false
def pDefM (mode : Nat) (fuel : Nat) (defs : List DefI) (ts : List Tok) : Option (DefI × DefA × List Tok) :=
  if mode = 0 then pDef false fuel defs ts
  else if mode = 1 then (pDef false fuel defs ts).orElse fun _ => pDef true fuel defs ts
  else pDef (critA fuel ts) fuel defs ts
def pDefs (mode : Nat) (fuel : Nat) :"""
assert body.count('def pDefs (fuel : Nat) :') == 1
body = body.replace('def pDefs (fuel : Nat) :', NEW)
body = body.replace('(pDef fuel defs ts).bind', '(pDefM mode fuel defs ts).bind').replace('(pDefs fuel f (defs', '(pDefs mode fuel f (defs')
t = t[:a] + body + t[b:]
a = t.index('def refParse'); b = t.index('def ParsesProgram')
t = t[:a] + """def refParse (mode : Nat) (ts : List UInt64) : Option (List DefA) :=
  (tokens ts).bind fun toks =>
    let fuel := 8 * toks.length + 8
    (pDefs mode fuel (toks.length + 1) [] toks).bind fun (ds, as) =>
      match ds.getLast? with
      | some d => if isMain d then some as else none
      | none => none

""" + t[b:]
t = t.replace('def ParsesProgram (ts : List UInt64) (p : List DefA) : Prop := refParse ts = some p', '')
a = t.index('def parseStr')
t = t[:a] + """def parseStr (mode : Nat) (s : String) : Option (List UInt64) :=
  (lexAll (s.length + 1) s.toUTF8.toList).bind fun ws => (DsSpec.ds ws).bind fun ts => (refParse mode ts).map serialize
end ParSpec
def main (args : List String) : IO Unit := do
  for f in args do
    let s ← IO.FS.readFile f
    let o := ParSpec.parseStr 0 s
    IO.println s!"{f} orig={o.isSome} B={(ParSpec.parseStr 1 s).isSome} A={(ParSpec.parseStr 2 s).isSome} sameB={o == none || o == ParSpec.parseStr 1 s} sameA={o == none || o == ParSpec.parseStr 2 s}"
"""
os.makedirs(C, exist_ok=True)
open(os.path.join(out, 'ParSpecB.lean'), 'w').write(t)
env = dict(os.environ, LEAN_PATH=C)
for m in ['Nano/Main/Prelude', 'Nano/Lexer/Lex2Spec', 'Nano/Lexer/DsSpec']:
    o = os.path.join(C, m + '.olean'); os.makedirs(os.path.dirname(o), exist_ok=True)
    subprocess.run(['lean', '-o', o, m + '.lean'], check=True, cwd=ROOT, env=env, stdout=subprocess.DEVNULL)
subprocess.run(['lean', '--tstack=1000000', '--run', os.path.join(out, 'ParSpecB.lean')] + files, check=True, env=env)
