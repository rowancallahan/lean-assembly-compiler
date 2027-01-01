#!/usr/bin/env python3
"""aes.py OUTDIR [REF]: the prototype on real text: the cipher of lean-aes (Keith Adler, MIT), read from the branch REF of this repository (origin/keep_round1_aes, folder login/lean-aes); nothing of it is copied here.
The defs are taken as they stand; left out: theorems, the tables (`sbox` is a formula here) and the key expansion (a list of words), for which `roundKey` below stands."""
import os, re, subprocess, sys
import test as T; F = T.F
REF = sys.argv[2] if len(sys.argv) > 2 else "origin/keep_round1_aes"
def part(f, want):
    t = subprocess.run(["git", "show", f"{REF}:login/lean-aes/AES/{f}.lean"], capture_output=True, text=True, check=True, cwd=T.H).stdout; t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    P = re.split(r"\n(?=\S)", t); return [p.rstrip() + "\n" for p in P if re.match(r"namespace |end |abbrev |structure |instance |def ", p) and (not p.startswith(("def ", "structure ")) or re.split(r"\W+", p)[1] in want)]
text = part("Basic", {"Word", "State", "map", "mapCols"}); assert text[0].startswith("namespace AES") and text[-1].startswith("end AES")
text = text[:-1] + part("GF", {"xtime", "mulLoop", "mul"})[1:-1] + ["def sbox (x : Byte) : Byte := mul x x ^^^ 0x63\n"] + part("Spec", {"subBytes", "shiftRows", "mixColumn", "mixColumns", "addRoundKey", "Nr", "cipherRounds", "cipher"})[1:]
text = "".join(text) + """def expand (k : UInt64) : Buf := bpush (bpush (bpush (bpush bnew (k * 3)) (k ^^^ 90)) (k + 7)) k
def roundKey (w : Buf) (r : Nat) : AES.State := let c : AES.Word := ⟨(bget w (r % 4).toUInt64).toUInt8, r.toUInt8, 1, (bget w 1).toUInt8⟩; ⟨c, c, c ^^^ c, c⟩
def m (x : List UInt8) : List UInt8 :=
  let c : AES.Word := ⟨(rd x 0).toUInt8, (rd x 1).toUInt8, 2, 3⟩
  let s := AES.cipher (roundKey (expand (rd x 2))) ⟨c, c, c, c ^^^ c⟩
  put (put (put (put [] s.c0.b0.toUInt64) s.c1.b1.toUInt64) s.c2.b2.toUInt64) s.c3.b3.toUInt64
"""
import names
flat = names.names(text); f = f"{T.O}/flat.lean"; open(f, "w").write(T.PRE + "namespace User\n" + text + "end User\n" + flat + "".join(f"#eval (User.m {i} == m {i} : Bool)\n" for i in ([], [1, 2, 3], [255, 128, 77]))); r = T.lean(f).split(); assert r == ["true"] * 3, r; assert "." not in re.sub(r"\.[a-z]\w*", "", flat); print("names.py: lean-aes' text without namespaces gives the same values in Lean")
s = F.Stage(text).run(); open(f"{T.O}/aes.nano", "w").write(F.text(s)); r, n = T.check("aes", text, False); print("BAD " + r if r else f"ok: {len(text.splitlines())} lines, {n} defs without functions as values; Lean proves m = m; expand is called {F.text(s).count('expand')-1} time")
try: print("nano:", "accepted" if T.nano(f"{T.V}/B2.bin", f"{T.O}/aes.nano", f"{T.O}/aes.rv", "800") else "")
except T.Refused as e: print("nano refuses it:", e)
sys.exit(bool(r) or T.DEEP[0] > 0)
