"""The field names Lean refuses, against `TypSpec.badFld`: Lean lists what it defines for structures with one field, two
fields and a nested structure (no field is called like one of these); a name is bad if Lean rejects a structure with a field
of that name.  Fails if the list and Lean differ, so a new Lean version cannot change it unseen."""
import re,subprocess,tempfile,os
ROOT=os.path.abspath(os.path.dirname(os.path.abspath(__file__))+"/../../..")
def lean(s):
    with tempfile.TemporaryDirectory() as d:
        open(d+"/a.lean","w").write(s); p=subprocess.run(["lean",d+"/a.lean"],capture_output=True,text=True); return p.stdout+p.stderr
o=lean("""import Lean
structure S1 where
  zz1 : UInt64
structure S2 where
  zz1 : UInt64
  zz2 : UInt64
structure S3 where
  zz1 : S1
  zz2 : UInt64
  zz3 : S2
open Lean in
run_meta do
  for (n, _) in (← getEnv).constants.map₂.toList do IO.println s!"C {n}"
""")
made={l.split(".")[1] for l in o.split("\n") if re.match(r"C S[123]\.",l)}-{"zz1","zz2","zz3"}
assert {"mk","rec","casesOn"}<=made,o
src=open(ROOT+"/Nano/Lexer/TypSpec.lean").read()
dec=lambda t:"".join(chr(int(b)) for b in re.findall(r"1, (\d+)",t))
mk=dec(re.search(r"def MK : W := \[14, (.*?)\]",src)[1])
blk=src[src.index("def badFld"):]; blk=blk[:blk.index("]]")+1]
lst={mk}|{dec(m) for m in re.findall(r"\[14, (.*?)\]",blk)}
bad={n for n in made|lst|{"ext","below","brecOn","toCtorIdx","inj","sizeOf","eta","size","case"} if ": error" in lean(f"structure P where\n  {n} : UInt64\n  y : UInt64\ndef f (p : P) : UInt64 := p.{n}\n")}
print("Lean makes",sorted(made)); print("refuses",sorted(bad)); assert bad==lst,(bad-lst,lst-bad); print("badFld is Lean's list")
