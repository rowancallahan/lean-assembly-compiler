#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""proofs.py OUT: for check.sh: the modules of proofs/ about the machine code of the base, for the next base (base.py). Each number that is an address, or the length of a piece, is replaced by the new one; what the text says is changed only where `ed` is: the contract of the firmware, and the record that reads (load.lean). Lean checks all of it anew."""
import base, os, re, sys
from base import H, ed
O = sys.argv[1]; NAMES = ["Base", "Machine", "Pieces", "Reads", "Moves", "Calls", "Gates", "Early"]; LONG = 46137344      # so long may an output be: an eighth of the work memory, rounded down to 4 MiB
def num(m):
    n = int(m[0], 0)
    if 0x83000000 <= n < 0x83200000: return str(n + 0x3000000)      # the records
    if 0x83200000 <= n < 0x83400000: return str(n + 0x5E00000)      # BUF, V and what lies behind it
    return {0x88000000: "0x8A000000", 0x84000000: "0x8A000000", 0x2000000: "0x5000000", 0x81200000: "0x83000000", 0x200000: str(LONG)}.get(n, m[0])
def put(n, t):
    p = f"{O}/{n}.lean"
    if not os.path.exists(p) or open(p).read() != t: open(p, "w").write(t)
ASKED = "c.reg 0 = F.fn 152 → i < F.devs → c.reg 1 = F.w8 (F.list + UInt64.ofNat (8 * i)) → c.reg 2 = F.real BLOCKS → slice c.mem BLOCKS 16 = BLOCK_IO → c.reg 8 = F.real (V + 240)"
EDITS = {"Base": [("def OUT : Nat := 0x200000", "def OUT : Nat := OUTPUT")], "Calls": [(".num 8 (Code.W + 0x200000)", ".num 8 (Code.W + OUTPUT)")],
    "Machine": [("  /-- HandleProtocol: what device `i` can do -/\n  open' : ∀ i a,", "  /-- HandleProtocol, at the start: what device `i` can do -/\n  open' : ∀ i a, a ≠ V + 240 →"),
        ("  /-- LocateProtocol: the screen -/", f"  /-- HandleProtocol, asked again before a read; only then the answer goes to V + 240. **Nothing is known of it**: the disk may be another one now, or none -/\n  again : ∀ i, {ASKED} → But c.mem c'.mem (V + 240) 8 ∧ s' = s\n  /-- LocateProtocol: the screen -/"),
        ("c.reg 0 = F.fn 312 ∨ c.reg 0 = F.fn 152 ∨ c.reg 0 = F.fn 320 →", "c.reg 0 = F.fn 312 ∨ (c.reg 0 = F.fn 152 ∧ c.reg 8 ≠ F.real (V + 240)) ∨ c.reg 0 = F.fn 320 →")],
    "Reads": [("  table : ∀ k < MANY,", "  handles : ∀ i < F.devs, ld8 m (HANDLES + 8 * i) = F.w8 (F.list + UInt64.ofNat (8 * i))\n  asks : ld8 m (V + 4248) = F.fn 152\n  name : slice m BLOCKS 16 = BLOCK_IO\n  table : ∀ k < MANY,"),
        ("fun k hk => g _ _ (h.table k hk)", "fun i hi => g _ _ (h.handles i hi) (.inr (.inr (.inr (by nums; omega)))), g _ _ h.asks (by decide), by rw [slice_congr fun i i1 i2 => e i (.inl (by nums at i2 ⊢; omega))]; exact h.name, fun k hk => g _ _ (h.table k hk)")]}
os.makedirs(O, exist_ok=True)
for n in NAMES:
    t = open(f"{H}/proofs/{n}.lean").read()
    if n == "Gates": i, j = t.index("def loadCode"), t.index("def keyCode"); t = t[:i] + open(f"{H}/nano/next/load.lean").read() + t[j:]
    if n in ("Calls", "Machine"): t = t.replace("Code.W + 0x200000", "Code.W + OUTPUT"); EDITS["Calls"] = []
    if n != "Early": t = re.sub(r"(?<![\w.])(0x[0-9A-Fa-f]+|\d{6,})(?!\w)", num, ed(t, EDITS.get(n, [])))      # Early: about `prep`, which is the same; its 0x200000 are pages
    put(n, t.replace("OUTPUT", "0x2000000"))
put("Many", ed(open(f"{H}/proofs/Many.lean").read(), [("=> 42", f"=> {len(re.findall(chr(34) + '[a-z0-9]+' + chr(34), re.search('(?s)def names.*?]', base.b)[0]))}")])); put("BaseCode", re.sub(r"(?s)/-- base.lean CODEDIR.*", "", base.b))
names = ["Many", "BaseCode"] + NAMES; dep = lambda n: [i for i in re.findall(r"^import (\w+)", open(f"{O}/{n}.lean").read(), re.M) if i in names]
open(f"{O}/Makefile", "w").write("all: " + " ".join(n + ".olean" for n in names) + "\n" + "".join(f"{n}.olean: {n}.lean ../one.sh ../ProgramDrive.olean {' '.join(i + '.olean' for i in dep(n))}\n\t@MORE=.. bash ../one.sh {n}\n" for n in names))
