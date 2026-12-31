#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""aesgaps.py LEAN-AES NANORUN COMPILER.bin PRELUDE.lean W [WHY.bin]: each definition that `encrypt` and `decrypt` of lean-aes need, unchanged through nano; then with the changes below, which nano takes; then without one of them at a time: is it needed? The definitions before it stand in their changed form. At the end the whole changed program is compared with Lean's `encrypt` and `decrypt`. UNPROVEN test glue."""
import os, re, subprocess, sys
A, NR, B, PRE, W = sys.argv[1:6]; WHY = sys.argv[6] if len(sys.argv) > 6 else None; sys.argv = [sys.argv[0], NR, B, PRE, W]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import gaps
F = {n: open(f"{A}/AES/{n}.lean").read() for n in ("Basic", "GF", "SBox", "Spec")}
def take(f, head):      # the text from `head` up to the next empty line, unchanged
    t = F[f]; assert t.count("\n" + head) == 1, (f, head, t.count("\n" + head)); i = t.index("\n" + head) + 1; j = t.index("\n\n", i); return t[i:j].rstrip() + "\n"
nodoc = lambda s: re.sub(r"(?m)^ *--.*\n|^ */--(?:.|\n)*?-/ *\n", "", s)
BY = ("a name for a type: `abbrev Byte := UInt8`", lambda s: re.sub(r"\bByte\b", "UInt8", s)); DOC = ("a comment on a field", nodoc); DER = ("`deriving`", lambda s: re.sub(r"\n  deriving .*", "", s)); U8 = ("a byte as a field", lambda s: re.sub(r": (Byte|UInt8)\b", ": UInt64", s))
sub = lambda gap, *l: (gap, lambda s: [s := s.replace(a, b) if a in s else (_ for _ in ()).throw(AssertionError((gap, a, s))) for a, b in l][-1])
def tab(name):      # 256 numbers, as a tree of `if`s over 32 numbers of 8 bytes
    v = [int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", take("SBox", f"def {name} : Array Byte"))]; assert len(v) == 256; w = [sum(v[8 * i + k] << 8 * k for k in range(8)) for i in range(32)]
    f = lambda a, n: hex(w[a]) if n == 1 else f"(if i < {a + n // 2} then {f(a, n // 2)} else {f(a + n // 2, n // 2)})"
    return f"def {name} (i : UInt64) : UInt64 := {f(0, 32)}\n"
bytes8 = ("a byte as a field", lambda s: re.sub(r"\b(sbox|invSbox) (w\.b\d)", r"(\1 \2.toUInt8).toUInt64", s))
mulw = ("a byte as a field", lambda s: re.sub(r"mul (0x0\w) (w\.b\d)", r"(mul \1 \2.toUInt8).toUInt64", s))
WM = ("a function as an argument", lambda s: re.sub(r"(\w+)\.map (\w+)", lambda m: "⟨" + ", ".join(f"{m[2]} {m[1]}.b{k}" for k in range(4)) + "⟩", s))
SC = ("a function as an argument", lambda s: re.sub(r"s\.mapCols \(Word\.map (\w+)\)", lambda m: "⟨" + ", ".join("⟨" + ", ".join(f"{m[1]} s.c{c}.b{k}" for k in range(4)) + "⟩" for c in range(4)) + "⟩", s))
SB = ("a byte as a field", lambda s: re.sub(r"\b(sbox|invSbox) (s\.c\d\.b\d)", r"(\1 \2.toUInt8).toUInt64", s))
MC = ("a function as an argument", lambda s: re.sub(r"s\.mapCols (\w+)", lambda m: "⟨" + ", ".join(f"{m[1]} s.c{c}" for c in range(4)) + "⟩", s))
XS = ("`instance`, and `^^^` on a structure", lambda s: s.replace("s ^^^ k", "sxor s k"))
D = [
 ("Byte", "abbrev Byte := UInt8\n", [("a name for a type: `abbrev Byte := UInt8`", lambda s: "")]),
 ("Word", take("Basic", "structure Word where"), [DOC, DER, BY, U8]),
 ("State", take("Basic", "structure State where"), [DOC, DER]),
 ("Word: ^^^", take("Basic", "instance : XorOp Word"), [("`instance`, and `^^^` on a structure", lambda s: s.splitlines()[0].replace("instance : XorOp Word := ⟨fun a b => ", "def wxor (a b : Word) : Word := ")[:-1] + "\n")]),
 ("State: ^^^", take("Basic", "instance : XorOp State"), [("`instance`, and `^^^` on a structure", lambda s: re.sub(r"a\.(c\d) \^\^\^ b\.c\d", r"wxor a.\1 b.\1", s.splitlines()[0].replace("instance : XorOp State := ⟨fun a b => ", "def sxor (a b : State) : State := ")[:-1]) + "\n")]),
 ("Word.map", take("Basic", "def map (f : Byte → Byte) (w : Word)"), [("a function as an argument", lambda s: "")]),
 ("State.mapCols", take("Basic", "def mapCols"), [("a function as an argument", lambda s: "")]),
 ("xtime", take("GF", "def xtime"), [BY]),
 ("mulLoop", take("GF", "def mulLoop"), [BY]),
 ("mul", take("GF", "def mul (a b"), [BY]),
 ("sboxTable", take("SBox", "def sboxTable"), [("a table: `Array Byte`, `#[..]`, `getD b.toNat 0`", lambda s: tab("sboxTable"))]),
 ("invSboxTable", take("SBox", "def invSboxTable"), [("a table: `Array Byte`, `#[..]`, `getD b.toNat 0`", lambda s: tab("invSboxTable"))]),
 ("sbox", take("SBox", "def sbox ("), [BY, ("a table: `Array Byte`, `#[..]`, `getD b.toNat 0`", lambda s: s.replace("sboxTable.getD b.toNat 0", "(sboxTable (b.toUInt64 / 8) >>> (b.toUInt64 % 8 * 8)).toUInt8"))]),
 ("invSbox", take("SBox", "def invSbox ("), [BY, ("a table: `Array Byte`, `#[..]`, `getD b.toNat 0`", lambda s: s.replace("invSboxTable.getD b.toNat 0", "(invSboxTable (b.toUInt64 / 8) >>> (b.toUInt64 % 8 * 8)).toUInt8"))]),
 ("subBytes", take("Spec", "def subBytes"), [SC, SB]),
 ("shiftRows", take("Spec", "def shiftRows"), []),
 ("mixColumn", take("Spec", "def mixColumn "), [mulw]),
 ("mixColumns", take("Spec", "def mixColumns"), [MC]),
 ("addRoundKey", take("Spec", "def addRoundKey"), [XS]),
 ("invShiftRows", take("Spec", "def invShiftRows"), []),
 ("invSubBytes", take("Spec", "def invSubBytes"), [SC, SB]),
 ("invMixColumn", take("Spec", "def invMixColumn "), [mulw]),
 ("invMixColumns", take("Spec", "def invMixColumns"), [MC]),
 ("Key", take("Spec", "structure Key where"), [DOC, DER]),
 ("rotWord", take("Spec", "def rotWord"), []),
 ("subWord", take("Spec", "def subWord"), [WM, bytes8]),
 ("rconByte", take("Spec", "def rconByte"), [BY, ("equations `| 0 | 1 | j + 2`; `Nat` in sums and as an argument", lambda s: "def rconByte : Nat → UInt8 → UInt8\n  | 0, a => a\n  | j + 1, a => rconByte j (xtime a)\n")]),
]
def verdict(t):
    n = gaps.nano(t); return n
def why(t):
    if not WHY: return ""
    open(W + "/y.lean", "w").write(t); o = W + "/y.txt"; subprocess.run([NR, WHY, W + "/y.lean", o, "1024"], capture_output=True); return open(o).read().strip()
M = "def m (x : List UInt8) : List UInt8 := put [] (rd x 0)\n"; done = ""
for name, t, ch in D:
    first = verdict(done + t + M) is not None; reason = "" if first else re.sub(r"^line \d+: ", "", why(done + t + M))[:110]
    def app(skip=None):
        s = t
        for i, (g, f) in enumerate(ch):
            if i != skip: s = f(s)
        return s
    full = app(); assert not ch or verdict(done + full + M) is not None, (name, full, why(done + full + M))
    need = [g + ("" if verdict(done + app(i) + M) is None else " (alone not needed)") for i, (g, _) in enumerate(ch)]
    print(f"{name:14} {'taken as it is' if first else 'refused: ' + reason}" + "".join(f"\n{'':17}- {g}" for g in need), flush=True); assert first == (not ch)
    done += nodoc(full) if full else ""
# the key and the rounds: here the changes hang together, so each definition stands beside the changed one, and the forms that stop it are named; each of these forms alone: forms.txt
FN = "a function that has caught a list: `roundKey (keyExpansion key)` as `rk : Nat → State`"; LS = "a list of structures: `List Word`, `::`, `getD (4 * r + 1) 0`"; NA = "`Nat` in `i % 8`, `i / 8`, `4 * r + 1`, `r - 1`"; PL = "more than 250 places: 8 words are 32 numbers, moved at once"; PL3 = "more than 250 places: a `Key` is 32 numbers, `encrypt` needs 350"; PL2 = "more than 250 places: five calls that give a `State` in one definition"; IX = "`instance`, and `^^^` on a structure"; HD = "arguments in front of the `:` together with equations"
E = [
 ("rcon", take("Spec", "def rcon (j"), "def rcon (j : UInt64) : Word := ⟨(rconAt 8 j 1).toUInt64, 0, 0, 0⟩\n", [NA]),
 ("Window", take("Spec", "structure Window where"), "", [DOC[0], PL]),
 ("nextWord", take("Spec", "def nextWord"), "def nextWord (i : UInt64) (w : Buf) : Word :=\n  let temp := word w (i - 1)\n  let temp :=\n    if i % 8 = 0 then wxor (subWord (rotWord temp)) (rcon (i / 8))\n    else if i % 8 = 4 then subWord temp\n    else temp\n  wxor (word w (i - 8)) temp\n", [PL, NA, IX]),
 ("expandFrom", take("Spec", "def expandFrom"), "def push (w : Buf) (a : Word) : Buf := bpush (bpush (bpush (bpush w a.b0) a.b1) a.b2) a.b3\ndef expandFrom : Nat → UInt64 → Buf → Buf\n  | 0, _, w => w\n  | n + 1, i, w => expandFrom n (i + 1) (push w (nextWord i w))\n", [LS, PL, NA]),
 ("keyExpansion", take("Spec", "def keyExpansion"), "def keyExpansion (k : Buf) : Buf := expandFrom 52 8 k\n", [LS, PL3]),
 ("roundKey", take("Spec", "def roundKey"), "def roundKey (w : Buf) (r : UInt64) : State :=\n  ⟨word w (4 * r), word w (4 * r + 1), word w (4 * r + 2), word w (4 * r + 3)⟩\n", [LS, NA]),
 ("Nr", take("Spec", "def Nr"), "", ["`Nr - 1` as an argument: " + NA]),
 ("cipherRounds", take("Spec", "def cipherRounds"), "def cipherRounds : Nat → Buf → UInt64 → State → State\n  | 0, _, _, s => s\n  | n + 1, w, r, s => cipherRounds n w (r + 1) (addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w r))\n", [FN, NA, HD]),
 ("cipher", take("Spec", "def cipher ("), "def lastRound (w : Buf) (s : State) : State := addRoundKey (shiftRows (subBytes s)) (roundKey w 14)\ndef cipher (w : Buf) (input : State) : State :=\n  let s := addRoundKey input (roundKey w 0)\n  lastRound w (cipherRounds 13 w 1 s)\n", [FN, NA, PL2]),
 ("invCipherRounds", take("Spec", "def invCipherRounds"), "def invCipherRounds : Nat → Buf → UInt64 → State → State\n  | 0, _, _, s => s\n  | n + 1, w, r, s =>\n    invCipherRounds n w (r - 1) (invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w r)))\n", [FN, NA, HD]),
 ("invCipher", take("Spec", "def invCipher ("), "def invLastRound (w : Buf) (s : State) : State := addRoundKey (invSubBytes (invShiftRows s)) (roundKey w 0)\ndef invCipher (w : Buf) (input : State) : State :=\n  let s := addRoundKey input (roundKey w 14)\n  invLastRound w (invCipherRounds 13 w 13 s)\n", [FN, NA, PL2]),
 ("encrypt", take("Spec", "def encrypt"), "def encrypt (key : Buf) (block : State) : State := cipher (keyExpansion key) block\n", [FN, PL3]),
 ("decrypt", take("Spec", "def decrypt"), "def decrypt (key : Buf) (block : State) : State := invCipher (keyExpansion key) block\n", [FN, PL3]),
]
done += "def rconAt : Nat → UInt64 → UInt8 → UInt8\n  | 0, _, a => a\n  | n + 1, j, a => if j = 1 then a else rconAt n (j - 1) (xtime a)\ndef word (w : Buf) (i : UInt64) : Word := ⟨bget w (4 * i), bget w (4 * i + 1), bget w (4 * i + 2), bget w (4 * i + 3)⟩\n"
for name, t, full, forms in E:
    if name == "Window":      # it is taken as a type if the comments go; what stops it is its size, in the first def that moves it
        x = verdict(done + nodoc(t) + "def slide (q : Window) (a : Word) : Window := ⟨q.w1, q.w2, q.w3, q.w4, q.w5, q.w6, q.w7, a⟩\n" + M) is None; assert x; print("places:", why(done + nodoc(t) + "def slide (q : Window) (a : Word) : Window := ⟨q.w1, q.w2, q.w3, q.w4, q.w5, q.w6, q.w7, a⟩\n" + M))
    first = verdict(done + t + M) is not None; assert first == (name == "Nr"), name; assert verdict(done + full + M) is not None, (name, why(done + full + M))
    print(f"{name:14} {'taken as it is, but not its use' if first else 'refused'}" + "".join(f"\n{'':17}- {g}" for g in forms), flush=True); done += full
W4 = lambda f, i: "⟨" + ", ".join(f"rd x {4 * i + k + f}" for k in range(4)) + "⟩"
done += "def keyOf : Nat → List UInt8 → UInt64 → Buf → Buf\n  | 0, _, _, w => w\n  | n + 1, x, i, w => keyOf n x (i + 1) (bpush w (rd x i))\ndef putw (o : Bytes) (a : Word) : Bytes := put (put (put (put o a.b0) a.b1) a.b2) a.b3\ndef puts' (r : State) : Bytes := putw (putw (putw (putw [] r.c0) r.c1) r.c2) r.c3\ndef block (x : List UInt8) : State := ⟨" + ", ".join(W4(33, i) for i in range(4)) + "⟩\ndef m (x : List UInt8) : List UInt8 := if rd x 0 = 0 then puts' (encrypt (keyOf 32 x 1 bnew) (block x)) else puts' (decrypt (keyOf 32 x 1 bnew) (block x))\n"
open(W + "/near.lean", "w").write(done); assert verdict(done) is not None, why(done); print("the changed program:", done.count("\n"), "lines")
# against lean-aes itself, and in Lean the changed text against nano's code
import random, statistics, time; R = random.Random(1); L = [(R.randbytes(32), R.randbytes(16)) for _ in range(40)] + [(bytes(range(32)), bytes.fromhex("00112233445566778899aabbccddeeff"))]
open(W + "/w.lean", "w").write("import AES.Spec\nopen AES\n" + "".join(f'#eval IO.println s!"OUT {{(encrypt (.ofNat 0x{k.hex()}) (.ofNat 0x{b.hex()})).toList}} {{(decrypt (.ofNat 0x{k.hex()}) (.ofNat 0x{b.hex()})).toList}}"\n' for k, b in L))
o = subprocess.run(["lean", W + "/w.lean"], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=os.environ["AESLIB"])); assert o.returncode == 0, o.stdout[:300]; want = [[eval(a) for a in re.findall(r"\[[^\]]*\]", l)] for l in o.stdout.splitlines()]; assert len(want) == len(L)
subprocess.run([NR, B, W + "/near.lean", W + "/near.bin", "1024"], check=True, capture_output=True); steps = []
for (k, b), w in zip(L, want):
    for e in (0, 1):
        open(W + "/in", "wb").write(bytes([e]) + k + b); q = subprocess.run([NR, W + "/near.bin", W + "/in", W + "/out", "64"], capture_output=True, text=True).stderr; assert list(open(W + "/out", "rb").read()) == w[e]; steps.append(int(re.search(r"(\d+) instructions", q)[1]))
assert want[-1][0] == list(bytes.fromhex("8ea2b7ca516745bfeafc49904b496089")); print(f"ok: {len(L)} keys and blocks, encrypted and decrypted, as lean-aes in Lean; FIPS 197, C.3; {statistics.median(steps):.0f} RISC-V instructions for one block with its key")
