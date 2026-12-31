#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""replay.py OUT: for replay.sh: the modules of ../proofs about the trusted base, as they are, for the text of the changed base (base.py). Only numbers are changed: how many programs there are, which one gives records, how much room the fonts and files have. What stands on the shell, or on what is new in this base, is left out: see DESKTOP_BASE.md"""
import os, re, sys
import base
P = os.path.dirname(os.path.abspath(__file__)) + "/../proofs/"; O = sys.argv[1]; read = lambda n: open(P + n + ".lean").read()
def ed(t, *rs):
    for a, b in rs: assert t.count(a) >= 1, a; t = t.replace(a, b)
    return t
def piece(n, a, b): t = read(n); i = t.index(a); return t[i:t.index(b, i)]
LE4 = "def le4 (n : Nat) : List UInt8 := " + piece("Path", "def four (n : Nat)", "\n").split(":= ")[1] + "\n"
NAMES = ["Many", "Base", "Machine", "Pieces", "Reads", "Moves", "Calls", "Gates", "Drawing", "Begins", "Finding", "Scanning", "Ready"]
EDITS = {"Scanning": [("Path.four", "Base.le4")], "Many": [("=> 42", "=> 3")], "Drawing": [("import Paint\n", ""), ("namespace Asm\n", "namespace Base\n" + piece("Paint", "def lit : ", "/--") + "end Base\nnamespace Asm\n")],
    "Begins": [("import Turns\n", "import Drawing\nnamespace Base\n" + piece("Start", "def INFO", "\n") + "\n" + piece("Paint", "def FONT", "\n") + "\n" + LE4 + "end Base\n"), ("font.length ≤ 65536", "font.length ≤ 1048576")]}
CUT = {"Gates": "def keyCode", "Ready": "/-- the pieces of the last part"}      # from here on it is not true of the changed base: the wait, and the end of the start
for n in NAMES:
    t = ed(read(n), *EDITS.get(n, [])); t = t[:t.index(CUT[n])] + "end Asm\n" if n in CUT else t
    t = re.sub(r"(=|≠|sem|program|rcd 3|rcd_nat 3|cmpi \d) 15\b", r"\1 2", t).replace("0x11000", "0x101000"); open(f"{O}/{n}.lean", "w").write(t)
open(O + "/BaseCode.lean", "w").write(re.sub(r"(?s)/-- base.lean CODEDIR.*", "", base.b))
