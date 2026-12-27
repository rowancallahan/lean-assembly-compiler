/- Nano/Lexer: the lexer for the self-language S (Testing/notes/NANO_V2_CHECKPOINT.md, "S = self-language").
Output Buf: tag bytes; tags: def 1, let 2, UInt64 3, Int64 4, number 5 (+ 8 LE value bytes), ( 6, ) 7, : 8, := 9, + 10, - 11, * 12, ; 13,
ident 14 (+ (1,byte)* + 0), `,` 15, × 16, → 17, | 18, => 19, < 20, == 23, &&& 26, ||| 27, <<< 28, >>> 29, ^^^ 22, / 24, % 25 (restricted set: no ≤ ≠ && || Int64; the source itself uses only == and < in conditions, so build_self_S.py needs no desugaring),
`<|` and `$` + space 52, `|>` 53 (pipeline sugar, removed by the desugar stage: t30),
[ 30, ] 31, if 32, then 33, else 34, Nat 35, Buf 36, List 37, UInt8 38, ↦ 71, fun 72, λ 73 (removed by the desugar stage: t126).  Whitespace = space, newline, CR before a newline.  A numeral with `_` separators or a prefix `0x`/`0X`, `0b`/`0B`, `0o`/`0O` (s36: its base; s34 checks, s35 values, both skip `_`) is a number token too.  Any other character: output empty.
An identifier that Lean would not accept (s84: it starts with ' or is a Lean keyword, KwRes.reserved; s83 the
keyword table (s85-s88), s82/s81 the word's bytes packed 8 to a word): output empty.
Internal kinds: 0 reject (also the word `open`), 90 skip, 91 end; trivia (SYNTAX_EXP.md): 92 namespace, 97 end, 98 section
(s23; the line: s13 spaces, the name, s22/s20 its form; emitted as the scope markers 48/49 + identifier, 50/51), 93 private,
94 dash-dash, 95 slash-dash (nested, to the matching dash-slash; after a doc opener s15 first skips Lean's whitespace),
96 `@[` (Lean's attribute grammar, names inline/reducible/simp/noinline/specialize (s16), to the `]`: s14; s40: at most one `reducible`); after a doc comment, an attribute, `private`: s17 (after Lean's whitespace, `@[`/`private`/`def`); after a
module doc: s24 (a command; s25 the scope words). Tags 39-47: len' rd len put bnew bsize bget bset bpush (= IR prim id + 38). -/
import Nano.Main.Chain
set_option linter.unusedVariables false
namespace C

def s0 (c : UInt64) : UInt64 :=
  if c < 48 then if c == 39 then 1 else 0
  else if c < 58 then 1
  else if c < 65 then 0
  else if c < 91 then 1
  else if c == 95 then 1
  else if c < 97 then 0
  else if c < 123 then 1
  else 0

def s1 : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, p => p
  | n + 1, x, p => if p < len x then if s0 (rd x p) == 1 then s1 n x (p + 1) else p else p

def s2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 1
  | n + 1, x, i, e => if i < e then if rd x i < 48 then 0 else if 57 < rd x i then 0 else s2 n x (i + 1) e else 1

def s3 (x : List UInt8) (p e : UInt64) : UInt64 :=
  let c := rd x p;
  let d := e - p;
  let r0 := 14;
  let r1 := if d == 4 then if c == 101 then if rd x (p + 1) == 108 then if rd x (p + 2) == 115 then if rd x (p + 3) == 101 then 34 else r0 else r0 else r0 else r0 else r0;
  let r2 := if d == 4 then if c == 116 then if rd x (p + 1) == 104 then if rd x (p + 2) == 101 then if rd x (p + 3) == 110 then 33 else r1 else r1 else r1 else r1 else r1;
  let r3 := if d == 2 then if c == 105 then if rd x (p + 1) == 102 then 32 else r2 else r2 else r2;
  let r4 := if d == 3 then if c == 108 then if rd x (p + 1) == 101 then if rd x (p + 2) == 116 then 2 else r3 else r3 else r3 else r3;
  let r5 := if d == 3 then if c == 100 then if rd x (p + 1) == 101 then if rd x (p + 2) == 102 then 1 else r4 else r4 else r4 else r4;
  let r6 := if d == 4 then if c == 76 then if rd x (p + 1) == 105 then if rd x (p + 2) == 115 then if rd x (p + 3) == 116 then 37 else r5 else r5 else r5 else r5 else r5;
  let r7 := if d == 3 then if c == 66 then if rd x (p + 1) == 117 then if rd x (p + 2) == 102 then 36 else r6 else r6 else r6 else r6;
  let r8 := if d == 3 then if c == 78 then if rd x (p + 1) == 97 then if rd x (p + 2) == 116 then 35 else r7 else r7 else r7 else r7;
  let r9 := if d == 5 then if c == 85 then if rd x (p + 1) == 73 then if rd x (p + 2) == 110 then if rd x (p + 3) == 116 then if rd x (p + 4) == 56 then 38 else r8 else r8 else r8 else r8 else r8 else r8;
  let r10 := if d == 6 then if c == 85 then if rd x (p + 1) == 73 then if rd x (p + 2) == 110 then if rd x (p + 3) == 116 then if rd x (p + 4) == 54 then if rd x (p + 5) == 52 then 3 else r9 else r9 else r9 else r9 else r9 else r9 else r9;
  let r11 := if d == 2 then if c == 114 then if rd x (p + 1) == 100 then 40 else r10 else r10 else r10;
  let r12 := if d == 3 then if c == 108 then if rd x (p + 1) == 101 then if rd x (p + 2) == 110 then 41 else r11 else r11 else r11 else r11;
  let r13 := if d == 4 then if c == 108 then if rd x (p + 1) == 101 then if rd x (p + 2) == 110 then if rd x (p + 3) == 39 then 39 else r12 else r12 else r12 else r12 else r12;
  let r14 := if d == 3 then if c == 112 then if rd x (p + 1) == 117 then if rd x (p + 2) == 116 then 42 else r13 else r13 else r13 else r13;
  let r15 := if d == 4 then if c == 98 then if rd x (p + 1) == 110 then if rd x (p + 2) == 101 then if rd x (p + 3) == 119 then 43 else r14 else r14 else r14 else r14 else r14;
  let r16 := if d == 5 then if c == 98 then if rd x (p + 1) == 115 then if rd x (p + 2) == 105 then if rd x (p + 3) == 122 then if rd x (p + 4) == 101 then 44 else r15 else r15 else r15 else r15 else r15 else r15;
  let r17 := if d == 4 then if c == 98 then if rd x (p + 1) == 103 then if rd x (p + 2) == 101 then if rd x (p + 3) == 116 then 45 else r16 else r16 else r16 else r16 else r16;
  let r18 := if d == 4 then if c == 98 then if rd x (p + 1) == 115 then if rd x (p + 2) == 101 then if rd x (p + 3) == 116 then 46 else r17 else r17 else r17 else r17 else r17;
  let r19 := if d == 5 then if c == 98 then if rd x (p + 1) == 112 then if rd x (p + 2) == 117 then if rd x (p + 3) == 115 then if rd x (p + 4) == 104 then 47 else r18 else r18 else r18 else r18 else r18 else r18;
  let r20 := if d == 3 then if c == 101 then if rd x (p + 1) == 110 then if rd x (p + 2) == 100 then 97 else r19 else r19 else r19 else r19;
  let r21 := if d == 4 then if c == 111 then if rd x (p + 1) == 112 then if rd x (p + 2) == 101 then if rd x (p + 3) == 110 then 0 else r20 else r20 else r20 else r20 else r20;
  let r22 := if d == 7 then if c == 115 then if rd x (p + 1) == 101 then if rd x (p + 2) == 99 then if rd x (p + 3) == 116 then if rd x (p + 4) == 105 then if rd x (p + 5) == 111 then if rd x (p + 6) == 110 then 98 else r21 else r21 else r21 else r21 else r21 else r21 else r21 else r21;
  let r23 := if d == 9 then if c == 110 then if rd x (p + 1) == 97 then if rd x (p + 2) == 109 then if rd x (p + 3) == 101 then if rd x (p + 4) == 115 then if rd x (p + 5) == 112 then if rd x (p + 6) == 97 then if rd x (p + 7) == 99 then if rd x (p + 8) == 101 then 92 else r22 else r22 else r22 else r22 else r22 else r22 else r22 else r22 else r22 else r22;
  let r24 := if d == 7 then if c == 112 then if rd x (p + 1) == 114 then if rd x (p + 2) == 105 then if rd x (p + 3) == 118 then if rd x (p + 4) == 97 then if rd x (p + 5) == 116 then if rd x (p + 6) == 101 then 93 else r23 else r23 else r23 else r23 else r23 else r23 else r23 else r23;
  let r25 := if d == 4 then if c == 104 then if rd x (p + 1) == 97 then if rd x (p + 2) == 118 then if rd x (p + 3) == 101 then 2 else r24 else r24 else r24 else r24 else r24;
  let r26 := if d == 3 then if c == 102 then if rd x (p + 1) == 117 then if rd x (p + 2) == 110 then 72 else r25 else r25 else r25 else r25;
  let r27 := if d == 5 then if c == 119 then if rd x (p + 1) == 104 then if rd x (p + 2) == 101 then if rd x (p + 3) == 114 then if rd x (p + 4) == 101 then 88 else r26 else r26 else r26 else r26 else r26 else r26;
  let r28 := if d == 9 then if c == 115 then if rd x (p + 1) == 116 then if rd x (p + 2) == 114 then if rd x (p + 3) == 117 then if rd x (p + 4) == 99 then if rd x (p + 5) == 116 then if rd x (p + 6) == 117 then if rd x (p + 7) == 114 then if rd x (p + 8) == 101 then 87 else r27 else r27 else r27 else r27 else r27 else r27 else r27 else r27 else r27 else r27;
  r28

def s4 (x : List UInt8) (p : UInt64) : UInt64 := if p < len x then
    let c := rd x p;
    let d := rd x (p + 1);
    let f := rd x (p + 2);
    if c == 32 then 90
    else if c == 10 then 90
    else if c == 13 then if d == 10 then 90 else 0
    else if c == 40 then 6
    else if c == 41 then 7
    else if c == 43 then 10
    else if c == 45 then if d == 45 then 94 else if d == 62 then 99 else 11
    else if c == 42 then 12
    else if c == 123 then 82
    else if c == 125 then 83
    else if c == 59 then 13
    else if c == 44 then 15
    else if c == 91 then 30
    else if c == 93 then 31
    else if c == 58 then if d == 61 then 9 else 8
    else if c == 61 then if d == 61 then 23 else if d == 62 then 19 else 0
    else if c == 38 then if d == 38 then if f == 38 then 26 else 64 else 0
    else if c == 124 then if d == 124 then if f == 124 then 27 else 65 else if d == 62 then 53 else 18
    else if c == 60 then if d == 60 then if f == 60 then 28 else 20 else if d == 124 then 52 else if d == 61 then 62 else 20
    else if c == 36 then if d == 32 then 52 else 0
    else if c == 62 then if d == 62 then if f == 62 then 29 else 60 else if d == 61 then 61 else 60
    else if c == 33 then if d == 61 then 63 else 66
    else if c == 195 then if d == 151 then 16 else 0
    else if c == 226 then if d == 134 then if f == 146 then 17 else if f == 166 then 71 else 0 else if d == 159 then if f == 168 then 84 else if f == 169 then 85 else 0 else 0
    else if c == 206 then if d == 187 then 73 else 0
    else if c == 47 then if d == 45 then 95 else 24
    else if c == 37 then 25
    else if c == 46 then 55
    else if c == 94 then if d == 94 then if f == 94 then 22 else 0 else 0
    else if c == 126 then if d == 126 then if f == 126 then 54 else 0 else 0
    else if c == 64 then if d == 91 then 96 else 0
    else if c < 48 then if c == 39 then s3 x p (s1 (len' x) x p) else 0
    else if c < 58 then if s2 (len' x) x p (s1 (len' x) x p) == 1 then 5 else 0
    else if s0 c == 1 then s3 x p (s1 (len' x) x p)
    else 0
  else 91

def s5 (x : List UInt8) (p k : UInt64) : UInt64 :=
  if k == 9 then p + 2
  else if k == 16 then p + 2
  else if k == 19 then p + 2
  else if k == 23 then p + 2
  else if k == 52 then p + 2
  else if k == 53 then p + 2
  else if k == 17 then p + 3
  else if k == 26 then p + 3
  else if k == 27 then p + 3
  else if k == 28 then p + 3
  else if k == 29 then p + 3
  else if k == 22 then p + 3
  else if k == 54 then p + 3
  else if k == 61 then p + 2
  else if k == 62 then p + 2
  else if k == 63 then p + 2
  else if k == 64 then p + 2
  else if k == 65 then p + 2
  else if k == 73 then p + 2
  else if k == 71 then p + 3
  else if k == 84 then p + 3
  else if k == 85 then p + 3
  else if k == 24 then p + 1
  else if k == 25 then p + 1
  else if k == 55 then p + 1
  else if k == 6 then p + 1
  else if k == 7 then p + 1
  else if k == 8 then p + 1
  else if k == 10 then p + 1
  else if k == 11 then p + 1
  else if k == 12 then p + 1
  else if k == 13 then p + 1
  else if k == 15 then p + 1
  else if k == 18 then p + 1
  else if k == 20 then p + 1
  else if k == 30 then p + 1
  else if k == 31 then p + 1
  else if k == 60 then p + 1
  else if k == 66 then p + 1
  else if k == 82 then p + 1
  else if k == 83 then p + 1
  else if k == 90 then p + 1
  else s1 (len' x) x p

def s6 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then s6 n x (i + 1) e (a * 10 + (rd x i - 48)) else a

def s28 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => 0
  | n + 1, x, i, e, a => if i < e then
      if 1844674407370955161 < a then 0
      else if a == 1844674407370955161 then (if 53 < rd x i then 0 else s28 n x (i + 1) e (a * 10 + (rd x i - 48)))
      else s28 n x (i + 1) e (a * 10 + (rd x i - 48))
    else 1

-- a hex digit's value (16: not a hex digit)
def s33 (c : UInt64) : UInt64 :=
  if c < 48 then 16 else if c < 58 then c - 48 else if c < 65 then 16 else if c < 71 then c - 55
  else if c < 97 then 16 else if c < 103 then c - 87 else 16

-- the largest a with a * b + (b - 1) or a * b + s38 b below 2^64: (2^64 - 1) / b, and s38 b = (2^64 - 1) % b (b = 16, 8, 2 or 10)
def s37 (b : UInt64) : UInt64 :=
  if b == 16 then 1152921504606846975 else if b == 8 then 2305843009213693951 else if b == 2 then 9223372036854775807
  else 1844674407370955161

def s38 (b : UInt64) : UInt64 := if b == 10 then 5 else b - 1

-- a * b + d is below 2^64: 1 (d < b)
def s39 (a d b : UInt64) : UInt64 :=
  if s37 b < a then 0 else if a == s37 b then (if s38 b < d then 0 else 1) else 1

-- base-b digits and `_` from i to e, a digit after each run of `_` and at the start (k = 1: a digit is needed), with a
-- value below 2^64 (accumulated from a): 1 (0: another byte, a `_` at the end, or too large)
def s34 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a, b, k => 0
  | n + 1, x, i, e, a, b, k => if i < e then
      if rd x i == 95 then s34 n x (i + 1) e a b 1
      else if s33 (rd x i) < b then
        if s39 a (s33 (rd x i)) b == 1 then s34 n x (i + 1) e (a * b + s33 (rd x i)) b 0 else 0
      else 0
    else if k == 0 then 1 else 0

-- the value of base-b digits from i to e, `_` skipped (accumulated from a)
def s35 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a, b => a
  | n + 1, x, i, e, a, b => if i < e then
      if rd x i == 95 then s35 n x (i + 1) e a b else s35 n x (i + 1) e (a * b + s33 (rd x i)) b
    else a

-- the base of the digit-led word from p to e: 16 (`0x…` / `0X…`), 2 (`0b…` / `0B…`), 8 (`0o…` / `0O…`), digits from p + 2;
-- 10 otherwise; 0: not digit-led, or `0_…`
def s36 (x : List UInt8) (p e : UInt64) : UInt64 :=
  if s33 (rd x p) < 10 then
    if rd x p == 48 then
      if p + 1 < e then
        if rd x (p + 1) == 120 then 16 else if rd x (p + 1) == 88 then 16
        else if rd x (p + 1) == 98 then 2 else if rd x (p + 1) == 66 then 2
        else if rd x (p + 1) == 111 then 8 else if rd x (p + 1) == 79 then 8
        else if rd x (p + 1) == 95 then 0 else 10
      else 10
    else 10
  else 0

def s7 : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, o => q0 o 0
  | n + 1, x, i, e, o => if i < e then s7 n x (i + 1) e (q0 (q0 o 1) (rd x i)) else q0 o 0

def s8 (v : UInt64) (o : Buf) : Buf := q0 (q0 (q0 (q0 (q0 (q0 (q0 (q0 o v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48))
    (v >>> 56)

def s11 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, d => 0
  | n + 1, x, i, d => if i < len x then
      if rd x i == 45 then if rd x (i + 1) == 47 then if d == 0 then i + 2 else s11 n x (i + 2) (d - 1) else s11 n x (i + 1) d
      else if rd x i == 47 then if rd x (i + 1) == 45 then s11 n x (i + 2) (d + 1) else s11 n x (i + 1) d
      else s11 n x (i + 1) d
    else 0

def s12 : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, b => i
  | n + 1, x, i, b => if i < len x then if rd x i == b then i else s12 n x (i + 1) b else i

def s13 : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if i < len x then if rd x i == 32 then s13 n x (i + 1) else i else i

def s21 : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if i < len x then if 96 < rd x i then if rd x i < 123 then s21 n x (i + 1) else i else i else i

def s20 (x : List UInt8) (a b : UInt64) : UInt64 :=
  let j := s21 (len' x) x (a + 1);
  if 64 < rd x a then if rd x a < 91 then if j < b then if s2 (len' x) x j b == 1 then
    if j == a + 3 then if rd x a == 73 then if rd x (a + 1) == 110 then if rd x (a + 2) == 116 then 0 else 1 else 1 else 1
    else if j == a + 5 then if rd x a == 70 then if rd x (a + 1) == 108 then if rd x (a + 2) == 111 then if rd x (a + 3) == 97 then if rd x (a + 4) == 116 then 0 else 1 else 1 else 1 else 1 else 1
    else 1
  else 0 else 0 else 0 else 0

def s22 (x : List UInt8) (q a b e k : UInt64) : UInt64 :=
  let v := if e < len x then (if rd x e == 10 then 1 else if rd x e == 13 then (if rd x (e + 1) == 10 then 1 else 0) else 0) else 1;
  if 0 == v then 0
  else if a == b then if k == 92 then 0 else 1
  else if k == 98 then 0 else if rd x q == 32 then s20 x a b else 0

def s16 (x : List UInt8) (p e : UInt64) : UInt64 :=
  let d := e - p;
  let c := rd x p;
  if d == 6 then
    if c == 105 then if rd x (p + 1) == 110 then if rd x (p + 2) == 108 then if rd x (p + 3) == 105 then if rd x (p + 4) == 110 then if rd x (p + 5) == 101 then 1 else 0 else 0 else 0 else 0 else 0 else 0
  else if d == 9 then
    if c == 114 then if rd x (p + 1) == 101 then if rd x (p + 2) == 100 then if rd x (p + 3) == 117 then if rd x (p + 4) == 99 then if rd x (p + 5) == 105 then if rd x (p + 6) == 98 then if rd x (p + 7) == 108 then if rd x (p + 8) == 101 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0
  else if d == 4 then
    if c == 115 then if rd x (p + 1) == 105 then if rd x (p + 2) == 109 then if rd x (p + 3) == 112 then 1 else 0 else 0 else 0 else 0
  else if d == 8 then
    if c == 110 then if rd x (p + 1) == 111 then if rd x (p + 2) == 105 then if rd x (p + 3) == 110 then if rd x (p + 4) == 108 then if rd x (p + 5) == 105 then if rd x (p + 6) == 110 then if rd x (p + 7) == 101 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0
  else if d == 10 then
    if c == 115 then if rd x (p + 1) == 112 then if rd x (p + 2) == 101 then if rd x (p + 3) == 99 then if rd x (p + 4) == 105 then if rd x (p + 5) == 97 then if rd x (p + 6) == 108 then if rd x (p + 7) == 105 then if rd x (p + 8) == 122 then if rd x (p + 9) == 101 then 1 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0 else 0
  else 0

def s14 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, ws, d => 0
  | n + 1, x, i, ws, d => if i < len x then
      if s0 (rd x i) == 1 then if d == 1 then 0 else s14 n x (i + 1) (if ws == 0 then i else ws) 0
      else
        let d2 := if ws == 0 then d else if s16 x ws i == 1 then 1 else 2;
        if d2 == 2 then 0
        else if rd x i == 32 then s14 n x (i + 1) 0 d2
        else if rd x i == 44 then if d2 == 1 then s14 n x (i + 1) 0 0 else 0
        else if rd x i == 93 then if d2 == 1 then i + 1 else 0
        else 0
    else 0

def s15 : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i => if i < len x then
      if rd x i == 32 then s15 n x (i + 1)
      else if rd x i == 10 then s15 n x (i + 1)
      else if rd x i == 13 then if rd x (i + 1) == 10 then s15 n x (i + 1) else 0
      else if rd x i == 9 then 0
      else if rd x i == 45 then if rd x (i + 1) == 45 then s15 n x (s12 (len' x) x (i + 1) 10) else i
      else if rd x i == 47 then if rd x (i + 1) == 45 then if rd x (i + 2) == 45 then i else if rd x (i + 2) == 33 then i
        else if s11 (len' x) x (i + 3) 0 == 0 then 0 else s15 n x (s11 (len' x) x (i + 3) 0) else i
      else i
    else i

def s19 (x : List UInt8) (j : UInt64) : UInt64 :=
  if rd x j == 100 then if rd x (j + 1) == 101 then if rd x (j + 2) == 102 then if s0 (rd x (j + 3)) == 0 then 1 else 0 else 0 else 0 else 0

def s18 (x : List UInt8) (j k : UInt64) : UInt64 :=
  if 0 < k then
    if rd x j == 112 then if rd x (j + 1) == 114 then if rd x (j + 2) == 105 then if rd x (j + 3) == 118 then if rd x (j + 4) == 97 then if rd x (j + 5) == 116 then if rd x (j + 6) == 101 then if s0 (rd x (j + 7)) == 0 then 1 else s19 x j else s19 x j else s19 x j else s19 x j else s19 x j else s19 x j else s19 x j else s19 x j
  else s19 x j

-- the kind (s3) of the word at j
def s45 (x : List UInt8) (j : UInt64) : UInt64 := s3 x j (s1 (len' x) x j)

def s17 (x : List UInt8) (i k : UInt64) : UInt64 :=
  let j := s15 (len' x) x i;
  if j == 0 then 0
  else if k == 2 then if rd x j == 64 then if rd x (j + 1) == 91 then 1 else s18 x j k
    else if s45 x j == 87 then 1 else s18 x j k
  else s18 x j k

def s23 (k : UInt64) : UInt64 := if k == 92 then 1 else if k == 97 then 1 else if k == 98 then 1 else 0

def s25 (x : List UInt8) (j : UInt64) : UInt64 :=
  let k := s45 x j;
  if k == 87 then 1 else s23 k

def s24 (x : List UInt8) (i : UInt64) : UInt64 :=
  let j := s15 (len' x) x i;
  if j == 0 then 0
  else if j < len x then
    if rd x j == 47 then if rd x (j + 1) == 45 then 1 else 0
    else if rd x j == 64 then if rd x (j + 1) == 91 then 1 else 0
    else if s18 x j 1 == 1 then 1
    else s25 x j
  else 0

-- the number of bytes `b` (98) from i to e, added to a: the number of `reducible`s in an attribute list
def s40 : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then s40 n x (i + 1) e (if rd x i == 98 then a + 1 else a) else a

-- the byte at q of the word ending at e (0 at or past e)
def s81 (x : List UInt8) (q e : UInt64) : UInt64 := if q < e then rd x q else 0

-- the 8 bytes from q of the word ending at e, little-endian (0 past e)
def s82 (x : List UInt8) (q e : UInt64) : UInt64 :=
  s81 x q e ||| (s81 x (q + 1) e <<< 8) ||| (s81 x (q + 2) e <<< 16) ||| (s81 x (q + 3) e <<< 24) |||
    (s81 x (q + 4) e <<< 32) ||| (s81 x (q + 5) e <<< 40) ||| (s81 x (q + 6) e <<< 48) ||| (s81 x (q + 7) e <<< 56)

-- s83 (the sum of s85-s88, each testing the words of some lengths): 1 if the word of length d whose bytes 0-7, 8-15,
-- 16-23, 24-31 are a, b, c, f (s82) is a Lean keyword (KwRes.resWords; generated by Testing/scripts/kwres_gen.py), else 0
def s85 (d a b c f : UInt64) : UInt64 :=
  if d == 2 then
    (if a == 29793 then 1 else 0) +
    (if a == 31074 then 1 else 0) +
    (if a == 28516 then 1 else 0) +
    (if a == 28265 then 1 else 0)
  else if d == 3 then
    (if a == 6711650 then 1 else 0) +
    (if a == 7499622 then 1 else 0) +
    (if a == 7632237 then 1 else 0) +
    (if a == 7104114 then 1 else 0) +
    (if a == 7959156 then 1 else 0)
  else if d == 4 then
    (if a == 1886351952 then 1 else 0) +
    (if a == 1953656659 then 1 else 0) +
    (if a == 1701869908 then 1 else 0) +
    (if a == 1668047203 then 1 else 0) +
    (if a == 1650551909 then 1 else 0) +
    (if a == 1836020326 then 1 else 0) +
    (if a == 1734501481 then 1 else 0) +
    (if a == 1232364908 then 1 else 0) +
    (if a == 1635018093 then 1 else 0) +
    (if a == 1953066351 then 1 else 0) +
    (if a == 1818322291 then 1 else 0) +
    (if a == 2003789939 then 1 else 0)
  else if d == 5 then
    (if a == 470020618337 then 1 else 0) +
    (if a == 461195539042 then 1 else 0) +
    (if a == 448345170275 then 1 else 0) +
    (if a == 495857003619 then 1 else 0) +
    (if a == 315234869608 then 1 else 0) +
    (if a == 517164396137 then 1 else 0) +
    (if a == 465490374508 then 1 else 0) +
    (if a == 478660485485 then 1 else 0) +
    (if a == 474416050030 then 1 else 0) +
    (if a == 521611145075 then 1 else 0) +
    (if a == 465625706101 then 1 else 0) +
    (if a == 444234036085 then 1 else 0) +
    (if a == 435610544247 then 1 else 0)
  else if d == 6 then
    (if a == 130178082824801 then 1 else 0) +
    (if a == 126943989692517 then 1 else 0) +
    (if a == 128034844735589 then 1 else 0) +
    (if a == 119212747157350 then 1 else 0) +
    (if a == 113723912251752 then 1 else 0) +
    (if a == 128034844732777 then 1 else 0) +
    (if a == 119264420195945 then 1 else 0) +
    (if a == 125861489962601 then 1 else 0) +
    (if a == 119165838194029 then 1 else 0) +
    (if a == 109287362686830 then 1 else 0) +
    (if a == 111555087790191 then 1 else 0) +
    (if a == 132394084823664 then 1 else 0) +
    (if a == 109304441107824 then 1 else 0) +
    (if a == 119212746171762 then 1 else 0) +
    (if a == 127961662514546 then 1 else 0) +
    (if a == 121437875889522 then 1 else 0) +
    (if a == 110386840822643 then 1 else 0) +
    (if a == 132359960557939 then 1 else 0) +
    (if a == 126939460038261 then 1 else 0) +
    (if a == 111490396024437 then 1 else 0) +
    (if a == 119165569691253 then 1 else 0)
  else if d == 7 then
    (if a == 27691665902762338 then 1 else 0) +
    (if a == 28548202775017573 then 1 else 0) +
    (if a == 32480047633037413 then 1 else 0) +
    (if a == 34177684928883046 then 1 else 0) +
    (if a == 28539428140183145 then 1 else 0) +
    (if a == 31091329986749804 then 1 else 0) +
    (if a == 31645543976691052 then 1 else 0) +
    (if a == 32481121341301101 then 1 else 0) +
    (if a == 32767011477283182 then 1 else 0) +
    (if a == 29382749079826286 then 1 else 0) +
    (if a == 30506403037864304 then 1 else 0) +
    (if a == 33892885966581616 then 1 else 0) +
    (if a == 28267771241330034 then 1 else 0) +
    (if a == 27988559997528435 then 1 else 0) +
    (if a == 30792314631055476 then 1 else 0)
  else 0

def s86 (d a b c f : UInt64) : UInt64 :=
  if d == 8 then
    (if a == 7809653406602519139 then 1 else 0) +
    (if a == 7310870969309884259 then 1 else 0) +
    (if a == 7453010390640911716 then 1 else 0) +
    (if a == 7165071359367279460 then 1 else 0) +
    (if a == 7305804385369681513 then 1 else 0) +
    (if a == 8246223294503871852 then 1 else 0) +
    (if a == 7162256609366270317 then 1 else 0) +
    (if a == 8391157610151440237 then 1 else 0) +
    (if a == 8675450682576170862 then 1 else 0) +
    (if a == 7957695015159099246 then 1 else 0) +
    (if a == 7453010351851726194 then 1 else 0) +
    (if a == 7089066471106442610 then 1 else 0) +
    (if a == 7022349239404361074 then 1 else 0) +
    (if a == 8315161591350195571 then 1 else 0) +
    (if a == 7310312400256331381 then 1 else 0) +
    (if a == 7308324465835925878 then 1 else 0)
  else if d == 9 then
    (if a == 7378394160214144083 then if b == 84 then 1 else 0 else 0) +
    (if a == 8391721685706110049 then if b == 101 then 1 else 0 else 0) +
    (if a == 7161130726638183012 then if b == 101 then 1 else 0 else 0) +
    (if a == 7310028700318266981 then if b == 99 then 1 else 0 else 0) +
    (if a == 7598259076469978725 then if b == 111 then 1 else 0 else 0) +
    (if a == 8532478939550215785 then if b == 101 then 1 else 0 else 0) +
    (if a == 8031450165274046057 then if b == 116 then 1 else 0 else 0) +
    (if a == 7310577382525465200 then if b == 100 then 1 else 0 else 0) +
    (if a == 8243122646346066035 then if b == 109 then 1 else 0 else 0) +
    (if a == 7956004975676059253 then if b == 116 then 1 else 0 else 0)
  else if d == 10 then
    (if a == 7815278482369375333 then if b == 29541 then 1 else 0 else 0) +
    (if a == 7596553777019711081 then if b == 25978 then 1 else 0 else 0) +
    (if a == 8675445159148937581 then if b == 29296 then 1 else 0 else 0) +
    (if a == 7598822094926013811 then if b == 28271 then 1 else 0 else 0) +
    (if a == 7016436049041908084 then if b == 29804 then 1 else 0 else 0) +
    (if a == 8385530335762538868 then if b == 26465 then 1 else 0 else 0)
  else if d == 11 then
    (if a == 8101247248953139811 then if b == 6516594 then 1 else 0 else 0) +
    (if a == 8386676005303578467 then if b == 6649449 then 1 else 0 else 0) +
    (if a == 6874010861743337065 then if b == 7500915 then 1 else 0 else 0) +
    (if a == 7020097400936359276 then if b == 6579577 then 1 else 0 else 0) +
    (if a == 8462931582047707501 then if b == 7562604 then 1 else 0 else 0) +
    (if a == 7953184771534971252 then if b == 6647137 then 1 else 0 else 0)
  else if d == 12 then
    (if a == 7810197660562121825 then if b == 1668244575 then 1 else 0 else 0) +
    (if a == 7596553815423083879 then if b == 1735289210 then 1 else 0 else 0) +
    (if a == 6873459993600682355 then if b == 1818453348 then 1 else 0 else 0)
  else if d == 13 then
    (if a == 7598524084642866532 then if b == 521341462382 then 1 else 0 else 0) +
    (if a == 6876843109324648292 then if b == 478678246774 then 1 else 0 else 0) +
    (if a == 7165071359367279460 then if b == 465524057183 then 1 else 0 else 0) +
    (if a == 7021216704024375911 then if b == 474365654132 then 1 else 0 else 0) +
    (if a == 7234308641135226732 then if b == 491496043077 then 1 else 0 else 0) +
    (if a == 8462384025006141294 then if b == 435610083700 then 1 else 0 else 0) +
    (if a == 7809078353699040885 then if b == 495874305385 then 1 else 0 else 0)
  else 0

def s87 (d a b c f : UInt64) : UInt64 :=
  if d == 14 then
    (if a == 6874584755139077484 then if b == 125780054139248 then 1 else 0 else 0) +
    (if a == 8243122646346066035 then if b == 108170569932653 then 1 else 0 else 0) +
    (if a == 8386105380227409268 then if b == 133463414828905 then 1 else 0 else 0)
  else if d == 15 then
    (if a == 6876549629797299554 then if b == 27988559997528435 then 1 else 0 else 0) +
    (if a == 7953743301866779239 then if b == 28259048196697966 then 1 else 0 else 0) +
    (if a == 8317666317476195945 then if b == 32441526037406068 then 1 else 0 else 0) +
    (if a == 7598249181000068713 then if b == 30806595380143214 then 1 else 0 else 0) +
    (if a == 7234308641135226732 then if b == 32723057050284613 then 1 else 0 else 0) +
    (if a == 7234308641135226732 then if b == 29113321704808791 then 1 else 0 else 0) +
    (if a == 7597132167297003373 then if b == 34166634381076835 then 1 else 0 else 0) +
    (if a == 7881667097752922228 then if b == 32210684679119973 then 1 else 0 else 0) +
    (if a == 7453010347690127988 then if b == 32199693859647583 then 1 else 0 else 0)
  else if d == 16 then
    (if a == 8097316434837662050 then if b == 7310575174727001458 then 1 else 0 else 0) +
    (if a == 6876549629797299554 then if b == 7165071359367279460 then 1 else 0 else 0) +
    (if a == 8101247248953139811 then if b == 7810197660562059122 then 1 else 0 else 0) +
    (if a == 8246195802669150823 then if b == 8245937404433756271 then 1 else 0 else 0) +
    (if a == 6875977836641018224 then if b == 8389759083187038566 then 1 else 0 else 0) +
    (if a == 7304666425193619828 then if b == 7957695011081254008 then 1 else 0 else 0)
  else if d == 17 then
    (if a == 7953203501636744033 then if b == 8391166496539112559 then if c == 115 then 1 else 0 else 0 else 0) +
    (if a == 8386093268503389540 then if b == 7815263158110479461 then if c == 101 then 1 else 0 else 0 else 0) +
    (if a == 8386093268503389540 then if b == 7022359186883175525 then if c == 120 then 1 else 0 else 0 else 0) +
    (if a == 7234308641135226732 then if b == 4712856934170124631 then if c == 116 then 1 else 0 else 0 else 0) +
    (if a == 8243122732010005874 then if b == 7883959476384527199 then if c == 112 then 1 else 0 else 0 else 0) +
    (if a == 7881667097752922228 then if b == 4715954297144435813 then if c == 116 then 1 else 0 else 0 else 0)
  else if d == 18 then
    (if a == 6876549629797299554 then if b == 7596553777019711081 then if c == 25978 then 1 else 0 else 0 else 0) +
    (if a == 6874026169006777700 then if b == 7160574292502935923 then if c == 29793 then 1 else 0 else 0 else 0) +
    (if a == 8532478939550215785 then if b == 7597414758864019301 then if c == 29806 then 1 else 0 else 0 else 0) +
    (if a == 8314035648611905390 then if b == 7810754013529464692 then if c == 28009 then 1 else 0 else 0 else 0) +
    (if a == 8243122732010005874 then if b == 7598527357325505375 then if c == 28781 then 1 else 0 else 0 else 0)
  else if d == 19 then
    (if a == 7953203501636744033 then if b == 8245933057960277103 then if c == 6579572 then 1 else 0 else 0 else 0) +
    (if a == 6876549629797299554 then if b == 8101247248953139811 then if c == 6516594 then 1 else 0 else 0 else 0) +
    (if a == 8243122732010005874 then if b == 6873453404901962847 then if c == 6775156 then 1 else 0 else 0 else 0) +
    (if a == 7018146845984844151 then if b == 8102931675030118251 then if c == 6644577 then 1 else 0 else 0 else 0)
  else 0

def s88 (d a b c f : UInt64) : UInt64 :=
  if d == 20 then
    (if a == 6876549629797299554 then if b == 6873459993600682355 then if c == 1818453348 then 1 else 0 else 0 else 0) +
    (if a == 8386676005303578467 then if b == 8104343417861273193 then if c == 1953393007 then 1 else 0 else 0 else 0) +
    (if a == 6874026169006777700 then if b == 8026936759884738153 then if c == 1936549234 then 1 else 0 else 0 else 0) +
    (if a == 7954884633607497074 then if b == 7810772769567958372 then if c == 1735289196 then 1 else 0 else 0 else 0)
  else if d == 21 then
    (if a == 6876549629797299554 then if b == 7165071359367279460 then if c == 465524057183 then 1 else 0 else 0 else 0) +
    (if a == 6874026169006777700 then if b == 7307218348732737909 then if c == 495756604015 then 1 else 0 else 0 else 0) +
    (if a == 6878251652255869303 then if b == 7234316346693023845 then if c == 435678704735 then 1 else 0 else 0 else 0)
  else if d == 23 then
    (if a == 8242266182220277107 then if b == 7451053246891258465 then if c == 32491047111390053 then 1 else 0 else 0 else 0)
  else if d == 24 then
    (if a == 6876549629797299554 then if b == 8101247248953139811 then if c == 7810197660562059122 then 1 else 0 else 0 else 0) +
    (if a == 6876549629797299554 then if b == 8246195802669150823 then if c == 8245937404433756271 then 1 else 0 else 0 else 0) +
    (if a == 6874026169006777700 then if b == 7739836591776819571 then if c == 7163384652495085413 then 1 else 0 else 0 else 0)
  else if d == 26 then
    (if a == 8243122732010005874 then if b == 7304682943605269855 then if c == 7598805597989662840 then if f == 28271 then 1 else 0 else 0 else 0 else 0)
  else if d == 28 then
    (if a == 6874026169006777700 then if b == 6874027303063808354 then if c == 8026936759884738153 then if f == 1936549234 then 1 else 0 else 0 else 0 else 0)
  else if d == 29 then
    (if a == 6874026169006777700 then if b == 6874027303063808354 then if c == 7307218348732737909 then if f == 495756604015 then 1 else 0 else 0 else 0 else 0)
  else 0

def s83 (d a b c f : UInt64) : UInt64 := s85 d a b c f + s86 d a b c f + s87 d a b c f + s88 d a b c f

-- 0: the word from p to e may be an identifier; 1: it starts with ' or is a Lean keyword (KwRes.reserved: rejected)
def s84 (x : List UInt8) (p e : UInt64) : UInt64 :=
  if rd x p == 39 then 1 else s83 (e - p) (s82 x p e) (s82 x (p + 8) e) (s82 x (p + 16) e) (s82 x (p + 24) e)

-- `w`: byte offsets (in text order) where a `;` token is put before the token that starts there, then one more word
-- (the output of the layout scan `l28`, Nano/Lexer/Lay.lean); `j`: the next of them.  1 = `p` is that offset
def s44 (w : Buf) (j p : UInt64) : UInt64 := if j + 1 < bsize w then (if bget w j == p then 1 else 0) else 0

def s9 : Nat → List UInt8 → UInt64 → Buf → Buf → UInt64 → Buf
  | 0, x, p, o, w, j => bnew
  | n + 1, x, p, o, w, j =>
    let k := s4 x p;
    if s44 w j p == 1 then s9 n x p (q0 o 13) w (j + 1)
    else if k == 0 then
      (let e := s1 (len' x) x p;
       let b := s36 x p e;
       let q := if b == 10 then p else p + 2;
       if b == 0 then bnew
       else if s34 (len' x) x q e 0 b 1 == 1 then s9 n x e (s8 (s35 (len' x) x q e 0 b) (q0 o 5)) w j else bnew)
    else if k == 91 then (if j + 1 == bsize w then o else bnew)
    else if k == 90 then s9 n x (p + 1) o w j
    else if k == 5 then if s28 (len' x) x p (s5 x p k) 0 == 1 then s9 n x (s5 x p k) (s8 (s6 (len' x) x p (s5 x p k) 0) (q0 o 5)) w j else bnew
    else if k == 14 then if rd x (s5 x p k) == 33 then bnew else if s84 x p (s5 x p k) == 0 then s9 n x (s5 x p k) (s7 (len' x) x p (s5 x p k) (q0 o 14)) w j else bnew
    else if k == 94 then s9 n x (s12 (len' x) x (p + 2) 10) o w j
    else if k == 99 then s9 n x (p + 2) (q0 o 17) w j
    else if s23 k == 1 then
      let q := s5 x p k;
      let a := s13 (len' x) x q;
      let b := s1 (len' x) x a;
      let e := s13 (len' x) x b;
      let m := if k == 97 then 49 else k0 + 48;
      let m2 := if k == 97 then 51 else k0 + 50;
      if s22 x q a b e k == 1 then
        if a == b then s9 n x e (q0 o m2) w j else s9 n x e (s7 (len' x) x a b (q0 (q0 o m) 14)) w j
      else bnew
    else if k == 93 then if s17 x (s5 x p k) 0 == 1 then s9 n x (s5 x p k) o w j else bnew
    else if k == 95 then
      let b := if rd x (p + 2) == 45 then s15 (len' x) x (p + 3) else if rd x (p + 2) == 33 then s15 (len' x) x (p + 3) else p + 3;
      if b == 0 then bnew else if s11 (len' x) x b 0 == 0 then bnew
      else if rd x (p + 2) == 45 then if s17 x (s11 (len' x) x b 0) 2 == 1 then s9 n x (s11 (len' x) x b 0) o w j else bnew
      else if rd x (p + 2) == 33 then if s24 x (s11 (len' x) x b 0) == 1 then s9 n x (s11 (len' x) x b 0) o w j else bnew
      else s9 n x (s11 (len' x) x b 0) o w j
    else if k == 96 then if s14 (len' x) x (p + 2) 0 0 == 0 then bnew
      else if s17 x (s14 (len' x) x (p + 2) 0 0) 1 == 1 then
        (if s40 (len' x) x (p + 2) (s14 (len' x) x (p + 2) 0 0) 0 < 2 then s9 n x (s14 (len' x) x (p + 2) 0 0) o w j else bnew)
      else bnew
    else if rd x (s5 x p k) == 33 then if s0 (rd x p) == 1 then bnew else s9 n x (s5 x p k) (q0 o k) w j
    else s9 n x (s5 x p k) (q0 o k) w j

-- the raw lexer: no `;` is put in (`s10`, Nano/Lexer/Lay.lean, is the lexer the driver calls: it handles a `let` without `;`)
def s43 (x : List UInt8) : Buf := s9 16777216 x 0 bnew (bpush bnew 0) 0

end C
