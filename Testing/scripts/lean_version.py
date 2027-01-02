#!/usr/bin/env python3
"""lean_version.py: nano reads a text as ONE version of Lean does, and that version stands in one place: the file lean-toolchain.  This checks that the other files which name it agree:
every other lean-toolchain, the two READMEs, the generated names, the reserved words, LEAN_UPDATE.md.  `why.sh` prints it from lean-toolchain.  A move of Lean is more than this
number: Testing/notes/LEAN_UPDATE.md.  Exit 1 on a difference (step generated)."""
import os, re, subprocess, sys
R = os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/../.."); rd = lambda f: open(f"{R}/{f}").read()
m = re.fullmatch(r"leanprover/lean4:v(\S+)\n", rd("lean-toolchain")); assert m; v = m[1]
P = {"README.md": f"(toolchain {v})", "Nano/README.md": f"(Lean {v})", "Testing/nano/v2self/names/lean.version": f"Lean (version {v},", "Testing/scripts/kwres_gen.py": f"every word of Lean {v}'s token table",
     "Nano/Lexer/KwRes.lean": f"the words of Lean {v}'s token table", "Testing/notes/LEAN_UPDATE.md": f"one Lean version (now\n{v})", "Testing/nano/v2self/leandiff/pairs.txt": f"answer of {v}`"}
T = subprocess.run(["git", "ls-files", "*lean-toolchain"], cwd=R, capture_output=True, text=True, check=True).stdout.split(); assert len(T) > 5
bad = [f for f in T if rd(f) != rd("lean-toolchain")] + [f for f, s in P.items() if s not in rd(f)]
for f in bad: print(f"{f} does not name Lean {v}")
print(f"lean_version: nano reads Lean {v}; {len(T)} toolchain files and {len(P)} texts, {len(bad)} differ"); sys.exit(1 if bad else 0)
