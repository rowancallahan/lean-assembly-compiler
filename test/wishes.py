#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""wishes.py OUT NANO: the smallest examples of NANO_WISHES.md, one after the other: does nano take them now, and do they give what Lean says? OUT/w/nanorun is made by nano/build.sh. Fails if one of them behaves otherwise than noted here: then the note is old. UNPROVEN test glue."""
import subprocess, sys, tempfile, re
O, N = sys.argv[1:]; V = N + "/Testing/nano/v2self"; H = "def m (x : List UInt8) : List UInt8 := "
WHY = {}      # name: (the program, what it gives for the input `abc`, or None if nano refuses it)
WHY["rd of a built list"] = (H + "let o := put [] 7; put o (rd o 0)", b"\7\7")
WHY["len of a built list"] = (H + "let o := put (put [] 7) 7; if len o < 900000 then put o (len o) else o", b"\7\7\2")
WHY["a function that reads what it writes"] = ("def f : Nat → List UInt8 → Bytes → Bytes\n  | 0, x, o => o\n  | n + 1, x, o => if len o < 5 then f n x (put o (rd o (len o - 1) + 1)) else o\n" + H + "f 9 x (put [] 65)", b"ABCDE")
WHY["two passes: a list is built, then read from its beginning"] = ("def a : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => if i < len x then a n x (i + 1) (put o (rd x i + 1)) else o\ndef b : Nat → Bytes → UInt64 → List UInt8 → List UInt8\n  | 0, t, i, o => o\n  | n + 1, t, i, o => if i < len t then b n t (i + 1) (put o (rd t (len t - 1 - i))) else o\n" + H + "let t := a 9 x 0 []; b 9 t 0 []", b"dcb")
WHY["the length in front of the list"] = ("def a : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, i, o => o\n  | n + 1, x, i, o => if i < len x then a n x (i + 1) (put o (rd x i)) else o\ndef c : Nat → Bytes → UInt64 → List UInt8 → List UInt8\n  | 0, t, i, o => o\n  | n + 1, t, i, o => if i < len t then c n t (i + 1) (put o (rd t i)) else o\n" + H + "let t := a 9 x 0 []; c 9 t 0 (put [] (len t))", b"\3abc")
WHY["two results of a function, as a pair"] = ("def f (x : List UInt8) (o : List UInt8) : List UInt8 × UInt64 := (put o 1, len x)\n" + H + "let (o, k) := f x []; put o k", b"\1\3")
WHY["a function for a list without the input"] = ("def f (o : Bytes) (a : UInt64) : Bytes := put (put o a) a\n" + H + "f [] (len x)", b"\3\3")
WHY["a record as state, with a list in it"] = ("structure S where\n  o : List UInt8\n  k : UInt64\ndef f (s : S) : S := { o := put s.o s.k, k := s.k + 1 }\n" + H + "let s : S := { o := [], k := 5 }; let t := f (f s); t.o", b"\5\6")
WHY["a number on the left of a shift"] = (H + "if 8 ≤ rd x 0 >>> 2 then put [] 1 else put [] 0", None)
WHY["one list in one branch, another in the other"] = (H + "let o := put [] 1; let q := put o 2; if rd x 0 == 0 then o else q", None)
WHY["a product in front of a shift"] = (H + "put [] (8 * rd x 0 >>> 3)", None)
WHY["a buffer read inside a chain of writes"] = (H + "let w := bnew; let w := bpush (bpush w 1) 2; let w := bset (bset w 0 (bget w 0 + 3)) 1 (bget w 1 + 3); put [] (bget w 1)", None)
WHY["a text"] = (H + 'txt "help"', None)
WHY["a function called none"] = ("def none (x : List UInt8) (o : List UInt8) : List UInt8 := put o 0\n" + H + "none x []", None)
def give(d, p):
    open(d + "/p", "w").write(p + "\n"); open(d + "/i", "wb").write(b"abc"); run = lambda c, i, o: subprocess.run([O + "/w/nanorun", c, d + "/" + i, d + "/" + o, "1024"], capture_output=True, text=True).stderr
    open(d + "/c", "wb").close(); run(V + "/B2.bin", "p", "c")
    if not open(d + "/c", "rb").read(): return None
    open(d + "/o", "wb").close(); s = run(d + "/c", "i", "o"); assert "a0 = 0" in s or "a0 = 1" in s, s; return open(d + "/o", "rb").read()
if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d: r = {n: give(d, p) for n, (p, _) in WHY.items()}
    for n, g in r.items(): print(("refused  " if g is None else "accepted ") + n + ("" if g == WHY[n][1] else f"   NOT AS NOTED: {g} for {WHY[n][1]}"))
    assert all(r[n] == w for n, (_, w) in WHY.items())
