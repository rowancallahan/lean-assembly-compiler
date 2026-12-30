#!/usr/bin/env python3
"""plant.py OUT [NAME ...] : planted mistakes in the rules for texts (OUT: the folder of run.sh).  Each is one change in a copy of nano; texts.py must find it.  Exit 1 if one is not found.  UNPROVEN test glue."""
import os, shutil, subprocess, sys
H = os.path.dirname(os.path.abspath(__file__)); R = os.path.abspath(H + "/../../.."); O = os.path.abspath(sys.argv[1]); sys.path.insert(0, H + "/../enumnative"); import both
P = {  # name: (file, old, new)
 "ident": ("StrSpec", "  [6, 14, 1, 34, 1, 105, 0, 14, 1, 34, 1, 84, 0, 55]", "  [6, 14, 1, 34, 1, 84, 0, 55]"),   # a text is a bare constructor; not found: a constructor in parentheses is no pattern either; see BACKUP
 "word": ("StrSpec", "num w ++ num (w.drop 8) ++", "num w ++ num (w.drop 7) ++"),
 "last": ("StrSpec", "7 :: blocks f (w.drop 32)", "7 :: blocks f (w.drop 33)"),
 "open": ("StrSpec", "LW ++ opens f (w.drop 32)", "LW ++ opens f (w.drop 31)"),   # one `(` too many when a block is full
 "order": ("StrSpec", "(body f r' (k + 1)).map (ARG ++ ctr k", "(body f r' (k + 1)).map (ARG ++ ctr (if k = 2 then 1 else k)"),   # the second text is the first
 "limit": ("Lex2Spec", "hexDig a < 8 then", "hexDig a < 16 then"),   # `\\x80` is one byte here and two in Lean
 "tab": ("Lex2Spec", "else if e = 116 then some (9, r)", "else if e = 116 then some (11, r)"),
 "break": ("Lex2Spec", "| c :: r => if 32 ≤ c ∧ c ≤ 126 ∧ c ≠ 92", "| c :: r => if 1 ≤ c ∧ c ≠ 92"),   # a line break or `é` in a text
 "zero": ("Lex2Spec", "if b = 0 then none else (text f r)", "if False then none else (text f r)"),
 "name": ("Lex2Spec", "((r'.head?.map isW).getD false) = false ∧ ", ""),   # `'a'.val.toUInt64x`
 "nat": ("Lex2Spec", "[8, if s = TONAT then 35 else 3, 7]", "[8, 3, 7]")}   # `'a'.toNat` is a `UInt64`
BACKUP = ("ident",)   # a second safeguard: no program is known that shows it is needed
bad = 0; names = sys.argv[2:] or list(P)
for n in names:
    D, ck = both.plant(O, R, n, "check", *P[n]); q = subprocess.run([sys.executable, H + "/texts.py", ck, D + "/t"], capture_output=True, text=True); assert "BAD" in q.stdout or q.returncode == 0, q.stderr[-1500:]
    f = q.returncode != 0; ok = f != (n in BACKUP); print(f"plant {n}: {'found' if f else 'NOT FOUND'}{' (as written down)' if ok and n in BACKUP else ''}", flush=True); bad += not ok; shutil.rmtree(D)
print(f"plant: {len(names)} planted mistakes, {bad} not as expected"); sys.exit(bool(bad))
