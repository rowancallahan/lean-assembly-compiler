-- SPDX-License-Identifier: GPL-2.0-only
-- parse: the lines typed so far as a tape, or why they are refused, or that a line more is wanted. What they mean is said in spec/Shell.lean; the tape is made by `code` in spec/ShellTape.lean
-- Input: the names of the tools, each with a 0 behind it, and a 0; the variables that are set, the same; the text
-- Output: 0 and the tape; 1 and why not; 2: a line more
-- A word on its way: 12, its letters, 15. In it 1 and 2 stand for * and ? outside of quotes, 3 NAME 4 for "$NAME", 5 for "$?", 16 for a quote. Between words: 6 `;` 7 a new line, 8 `|`, 9 `&&`, 10 `||`, 11 `<`
-- The tape: words as above, without 16. 21 begins a tool with its words, 11 and a word: its file; 22: the tools since the last command are a pipeline, run it. 23 NAME 4 and a word: x=word. 24 .. 27: `&&`; 25 .. 27: `||`; 26 .. 28 .. 27: then, else, fi. 29: status 0. 30 NAME 4, words, 31 .. 27: for
-- stdin: yes
def lower (b : UInt64) : UInt64 := if 97 ≤ b && b ≤ 122 then 1 else 0
def digit (b : UInt64) : UInt64 := if 48 ≤ b && b ≤ 57 then 1 else 0
def letter (b : UInt64) : UInt64 := if lower b == 1 || digit b == 1 || (65 ≤ b && b ≤ 90) || b == 95 then 1 else 0
-- what may stand outside of quotes: also * ? - . / : , + = % @ ^
def plain (b : UInt64) : UInt64 := if letter b == 1 || (42 ≤ b && b ≤ 47) || b == 58 || b == 61 || b == 63 || b == 64 || b == 37 || b == 94 then 1 else 0
def star (b : UInt64) : UInt64 := if b == 42 then 1 else if b == 63 then 2 else b
/- ---- the letters -/
-- where the letters from i on end; and are they a name: small letters, digits, _, the first a small letter
def run : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if letter (rd x i) == 1 then run n x (i + 1) else i
def nam : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, e => 1
  | n + 1, x, i, e => if i < e then (if lower (rd x i) == 1 || digit (rd x i) == 1 || rd x i == 95 then nam n x (i + 1) e else 0) else 1
def isName (x : List UInt8) (i e : UInt64) : UInt64 := if lower (rd x i) == 1 then nam (len' x) x i e else 0
def copy : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then copy n x (i + 1) e (put o (rd x i)) else o
-- the end of a word, if one is open; its beginning, if none is
def shut (w : UInt64) (o : Bytes) : Bytes := if w == 1 then put o 15 else o
def opened (w : UInt64) (o : Bytes) : Bytes := if w == 1 then o else put o 12
-- the text from i on as words and signs. q: 1 inside of '..', 2 inside of ".."; w: 1 if a word is open, d: 1 if it is digits so far. With them 0, or why not: a number * 2^32, or 2 * 2^32 if the text is not at its end
def lex : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8 × UInt64
  | 0, x, i, q, w, d, o => (o, 12884901888)
  | n + 1, x, i, q, w, d, o =>
    let b := rd x i;
    if len x ≤ i then (if q == 0 then (shut w o, 0) else (o, 8589934592)) else
    if q == 1 then (if b == 39 then lex n x (i + 1) 0 1 0 o else lex n x (i + 1) 1 1 0 (put o b)) else
    if q == 2 then
      (if b == 34 then lex n x (i + 1) 0 1 0 o else
       if b == 92 || b == 96 || b == 33 then (o, b * 1099511627776) else
       if b == 36 then
         (if rd x (i + 1) == 63 then lex n x (i + 2) 2 1 0 (put o 5) else
          let r : UInt64 := if rd x (i + 1) == 123 then 1 else 0;
          let e := run (len' x) x (i + 1 + r);
          if isName x (i + 1 + r) e == 0 then (o, 34359738368) else
          if r == 1 && rd x e != 125 then (o, 38654705664) else lex n x (e + r) 2 1 0 (put (copy (len' x) x (i + 1 + r) e (put o 3)) 4))
       else lex n x (i + 1) 2 1 0 (put o b)) else
    if b == 32 then lex n x (i + 1) 0 0 0 (shut w o) else
    if b == 10 then lex n x (i + 1) 0 0 0 (put (shut w o) 7) else
    if b == 59 then lex n x (i + 1) 0 0 0 (put (shut w o) 6) else
    if b == 124 then (if rd x (i + 1) == 124 then lex n x (i + 2) 0 0 0 (put (shut w o) 10) else lex n x (i + 1) 0 0 0 (put (shut w o) 8)) else
    if b == 38 then (if rd x (i + 1) == 38 then lex n x (i + 2) 0 0 0 (put (shut w o) 9) else (o, 17179869184)) else
    if b == 60 then (if rd x (i + 1) == 60 then (o, 21474836480) else if w == 1 && d == 1 then (o, 25769803776) else lex n x (i + 1) 0 0 0 (put (shut w o) 11)) else
    if b == 39 then lex n x (i + 1) 1 1 0 (put (opened w o) 16) else
    if b == 34 then lex n x (i + 1) 2 1 0 (put (opened w o) 16) else
    if plain b == 1 then lex n x (i + 1) 0 1 (if digit b == 1 && (w == 0 || d == 1) then 1 else 0) (put (opened w o) (star b)) else
    if b == 36 then (o, 30064771072) else (o, b * 1099511627776)
/- ---- the grammar. t: the words and signs -/
-- 1 if the word at p is s, without quotes
def named : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, p, s => 0
  | n + 1, t, p, s => if s == 0 then (if rd t p == 15 then 1 else 0) else if rd t p == s &&& 255 then named n t (p + 1) (s >>> 8) else 0
def is (t : Bytes) (p s : UInt64) : UInt64 := if rd t p == 12 then named 9 t (p + 1) s else 0
-- behind the word at p; behind the new lines at p
def past : Nat → Bytes → UInt64 → UInt64
  | 0, t, p => p
  | n + 1, t, p => if p < len t then (if rd t p == 15 then p + 1 else past n t (p + 1)) else p
def lines : Nat → Bytes → UInt64 → UInt64
  | 0, t, p => p
  | n + 1, t, p => if rd t p == 7 then lines n t (p + 1) else p
def words : Nat → Bytes → UInt64 → UInt64
  | 0, t, p => p
  | n + 1, t, p => if rd t p == 12 then words n t (past (len' t) t p) else p
-- is there one of these letters in the word at p? 1: a * or ? ; 2: an assignment, and then where its = is
-- 1 if there is a quote, a variable or a number in it
def quoted : Nat → Bytes → UInt64 → UInt64
  | 0, t, p => 0
  | n + 1, t, p => if rd t p == 15 then 0 else if rd t p == 16 then 1 else quoted n t (p + 1)
def starred : Nat → Bytes → UInt64 → UInt64
  | 0, t, p => 0
  | n + 1, t, p => if rd t p == 15 then 0 else if rd t p == 1 || rd t p == 2 then 1 else starred n t (p + 1)
def equal : Nat → Bytes → UInt64 → UInt64
  | 0, t, p => 0
  | n + 1, t, p => if letter (rd t p) == 1 then equal n t (p + 1) else if rd t p == 61 then p else 0
def small : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, i, e => 1
  | n + 1, t, i, e => if i < e then (if lower (rd t i) == 1 || digit (rd t i) == 1 || rd t i == 95 then small n t (i + 1) e else 0) else 1
def sname (t : Bytes) (i e : UInt64) : UInt64 := if lower (rd t i) == 1 then small (len' t) t i e else 0
-- the letters i .. e - 1 of t, without the quotes; k: * and ? are letters
def take : Nat → Bytes → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, t, i, e, k, o => o
  | n + 1, t, i, e, k, o => if i < e then take n t (i + 1) e k (if rd t i == 16 then o else if k == 1 && rd t i == 1 then put o 42 else if k == 1 && rd t i == 2 then put o 63 else put o (rd t i)) else o
-- a tool: where it ends, or why not. c: 1 if a word was there, f: 1 if a file
def tool : Nat → Bytes → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, p, c, f => p
  | n + 1, t, p, c, f =>
    if rd t p == 12 then tool n t (past (len' t) t p) 1 f else
    if rd t p == 11 then
      (if rd t (p + 1) == 12 then (if f == 1 || starred (len' t) t (p + 1) == 1 then 42949672960 else tool n t (past (len' t) t (p + 1)) c 1) else 47244640256) else
    if c == 0 then 51539607552 else p
-- its words; its file
def wrds : Nat → Bytes → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, t, p, e, o => o
  | n + 1, t, p, e, o =>
    if p < e then (if rd t p == 11 then wrds n t (past (len' t) t (p + 1)) e o else wrds n t (past (len' t) t p) e (take (len' t) t p (past (len' t) t p) 0 o)) else o
def file : Nat → Bytes → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, t, p, e, o => o
  | n + 1, t, p, e, o => if p < e then (if rd t p == 11 then take (len' t) t p (past (len' t) t (p + 1)) 0 o else file n t (past (len' t) t p) e o) else o
def closes (t : Bytes) (p : UInt64) : UInt64 := if is t p 0x6e656874 == 1 || is t p 0x66696c65 == 1 || is t p 0x65736c65 == 1 || is t p 0x6966 == 1 || is t p 0x6f64 == 1 || is t p 0x656e6f64 == 1 then 1 else 0
def foreign (t : Bytes) (p : UInt64) : UInt64 := if is t p 0x656c696877 == 1 || is t p 0x6c69746e75 == 1 || is t p 0x65736163 == 1 || is t p 0x7463656c6573 == 1 || is t p 0x6e6f6974636e7566 == 1 || is t p 0x656d6974 == 1 || is t p 0x636f72706f63 == 1 || is t p 0x6e69 == 1 then 1 else 0
-- the word s is wanted at p: behind it; or why not, m
def want (t : Bytes) (p s m : UInt64) : UInt64 := if len t ≤ p then 8589934592 else if is t p s == 1 then past (len' t) t p else m
-- k: 0 a pipeline, 1 a command, 2 what is behind `if`, 3 `&&` and `||` behind a command, 4 commands up to the end or a word like `fi`. With the tape: where it ends, or why not
def go : Nat → Bytes → UInt64 → UInt64 → List UInt8 → List UInt8 × UInt64
  | 0, t, k, p, o => (o, 12884901888)
  | n + 1, t, k, p, o =>
    if k == 0 then
      let e := tool (len' t) t p 0 0;
      if 4294967296 ≤ e then (o, e) else
      let o := file (len' t) t p e (wrds (len' t) t p e (put o 21));
      if rd t e == 8 then
        let q := lines (len' t) t (e + 1);
        if len t ≤ q then (o, 8589934592) else go n t 0 q o
      else (put o 22, e)
    else if k == 1 then
      if len t ≤ p then (o, 8589934592) else
      if is t p 0x6669 == 1 then go n t 2 (past (len' t) t p) o else
      if is t p 0x726f66 == 1 then
        let a := past (len' t) t p;
        if len t ≤ a then (o, 8589934592) else
        if rd t a != 12 then (o, 55834574848) else
        let b := past (len' t) t a;
        if quoted (len' t) t (a + 1) == 1 then (o, 55834574848) else
        if sname t (a + 1) (b - 1) == 0 then (o, 60129542144) else
        let c := want t b 0x6e69 137438953472;
        if 4294967296 ≤ c then (o, c) else
        let e := words (len' t) t c;
        if len t ≤ e then (o, 8589934592) else
        if rd t e != 6 && rd t e != 7 then (o, 64424509440) else
        let f := want t (lines (len' t) t (e + 1)) 0x6f64 141733920768;
        if 4294967296 ≤ f then (o, f) else
        let (o, g) := go n t 4 f (put (take (len' t) t c e 0 (put (take (len' t) t (a + 1) (b - 1) 0 (put o 30)) 4)) 31);
        if 4294967296 ≤ g then (o, g) else
        let h := want t g 0x656e6f64 146028888064;
        if 4294967296 ≤ h then (o, h) else (put o 27, h)
      else
      if closes t p == 1 then (o, 68719476736) else
      if foreign t p == 1 then (o, 73014444032) else
      let e : UInt64 := if rd t p == 12 then equal (len' t) t (p + 1) else 0;
      if e ≤ p + 1 then go n t 0 p o else
      if sname t (p + 1) e == 0 then (o, 77309411328) else
      let q := past (len' t) t p;
      if rd t q == 12 || rd t q == 11 || rd t q == 8 then (o, 81604378624) else
      (take (len' t) t (e + 1) q 1 (put (put (take (len' t) t (p + 1) e 0 (put o 23)) 4) 12), q)
    else if k == 2 then
      let (o, a) := go n t 4 p o;
      if 4294967296 ≤ a then (o, a) else
      let b := want t a 0x6e656874 128849018880;
      if 4294967296 ≤ b then (o, b) else
      let (o, c) := go n t 4 b (put o 26);
      if 4294967296 ≤ c then (o, c) else
      if is t c 0x66696c65 == 1 then
        let (o, d) := go n t 2 (past (len' t) t c) (put o 28);
        if 4294967296 ≤ d then (o, d) else (put o 27, d)
      else if is t c 0x65736c65 == 1 then
        let (o, d) := go n t 4 (past (len' t) t c) (put o 28);
        if 4294967296 ≤ d then (o, d) else
        let f := want t d 0x6966 133143986176;
        if 4294967296 ≤ f then (o, f) else (put o 27, f)
      else
        let f := want t c 0x6966 133143986176;
        if 4294967296 ≤ f then (o, f) else (put (put (put o 28) 29) 27, f)
    else if k == 3 then
      if rd t p == 9 || rd t p == 10 then
        let (o, a) := go n t 1 (lines (len' t) t (p + 1)) (put o (rd t p + 15));
        if 4294967296 ≤ a then (o, a) else go n t 3 a (put o 27)
      else (o, p)
    else
      let (o, a) := go n t 1 (lines (len' t) t p) o;
      if 4294967296 ≤ a then (o, a) else
      let (o, b) := go n t 3 a o;
      if 4294967296 ≤ b then (o, b) else
      if len t ≤ b || closes t b == 1 then (o, b) else
      if rd t b == 6 || rd t b == 7 then
        let c := lines (len' t) t (b + 1);
        if len t ≤ c || closes t c == 1 then (o, c) else go n t 4 c o
      else (o, 85899345920)
/- ---- the checks of the tape. The names in x begin at i; an empty one is the end -/
-- 1 if the word of the tape at p, up to a z, is the name at i
def same : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64 → UInt64
  | 0, x, i, t, p, z => 0
  | n + 1, x, i, t, p, z => if rd x i == 0 then (if rd t p == z then 1 else 0) else if rd x i == rd t p then same n x (i + 1) t (p + 1) z else 0
def zero : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i + 1 else zero n x (i + 1)
def known : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64 → UInt64
  | 0, x, i, t, p, z => 0
  | n + 1, x, i, t, p, z => if rd x i == 0 then 0 else if same (len' x) x i t p z == 1 then 1 else known n x (zero (len' x) x i) t p z
def ends : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i => if rd x i == 0 then i + 1 else ends n x (zero (len' x) x i)
def tools : Nat → List UInt8 → Bytes → UInt64 → UInt64
  | 0, x, t, p => 1
  | n + 1, x, t, p => if p < len t then (if rd t p == 21 && known (len' x) x 0 t (p + 2) 15 == 0 then 0 else tools n x t (p + 1)) else 1
-- 1 if the name at i of the tape is the one at p, up to a 4 in both
def alike : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, i, p => 0
  | n + 1, t, i, p => if rd t i == rd t p then (if rd t i == 4 then 1 else alike n t (i + 1) (p + 1)) else 0
def gives : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, i, p => 0
  | n + 1, t, i, p => if i < len t then (if (rd t i == 23 || rd t i == 30) && alike (len' t) t (i + 1) p == 1 then 1 else gives n t (i + 1) p) else 0
def vars : Nat → List UInt8 → UInt64 → Bytes → UInt64 → UInt64
  | 0, x, i, t, p => 1
  | n + 1, x, i, t, p => if p < len t then (if rd t p == 3 && known (len' x) x i t (p + 1) 4 == 0 && gives (len' t) t 0 (p + 1) == 0 then 0 else vars n x i t (p + 1)) else 1
-- behind a * no / and no variable; s: 1 if there was one in this word
def stars : Nat → Bytes → UInt64 → UInt64 → UInt64
  | 0, t, p, s => 1
  | n + 1, t, p, s =>
    if p < len t then
      let b := rd t p;
      if b == 15 then stars n t (p + 1) 0 else if b == 1 || b == 2 then stars n t (p + 1) 1 else if s == 1 && (b == 47 || b == 3 || b == 5) then 0 else stars n t (p + 1) s
    else 1
/- ---- what is said -/
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
-- the word that is wanted
def wish (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 :=
  if c == 30 then lit 8 x 0x6e656874 o else
  if c == 31 then lit 8 x 0x6966 o else
  if c == 32 then lit 8 x 0x6e69 o else
  if c == 33 then lit 8 x 0x6f64 o else
  if c == 34 then lit 8 x 0x656e6f64 o else o
def say (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 :=
  if c == 3 then lit 8 x 0x676e6f6c206f6f74 o else
  if c == 4 then lit 8 x 0x657265 (lit 8 x 0x68206e776f6e6b20 (lit 8 x 0x746f6e2073692026 o)) else
  if c == 5 then lit 8 x 0x65726568 (lit 8 x 0x206e776f6e6b2074 (lit 8 x 0x6f6e207369203c3c o)) else
  if c == 6 then lit 8 x 0x65726568206e776f (lit 8 x 0x6e6b20746f6e2073 (lit 8 x 0x69203c20666f2074 (lit 8 x 0x6e6f7266206e6920 (lit 8 x 0x7265626d756e2061 o)))) else
  if c == 7 then lit 8 x 0x222e2e2220 (lit 8 x 0x666f20656469736e (lit 8 x 0x6920796c6e6f2024 o)) else
  if c == 8 then lit 8 x 0x3f2072 (lit 8 x 0x6f202c7372657474 (lit 8 x 0x656c206c6c616d73 (lit 8 x 0x206e6920656d616e (lit 8 x 0x2061206562207473 (lit 8 x 0x756d206572656874 (lit 8 x 0x2024207265746661 o)))))) else
  if c == 9 then lit 8 x 0x7d656d61 (lit 8 x 0x6e7b2420796c6e6f o) else
  if c == 10 then lit 8 x 0x3f (lit 8 x 0x20646e61202a2074 (lit 8 x 0x756f68746977202c (lit 8 x 0x3c20726574666120 (lit 8 x 0x656c696620656e6f o)))) else
  if c == 11 then lit 8 x 0x3c20726574666120 (lit 8 x 0x6465746e61772073 (lit 8 x 0x6920656c69662061 o)) else
  if c == 12 then lit 8 x 0x6465746e61772073 (lit 8 x 0x69206c6f6f742061 o) else
  if c == 13 then lit 8 x 0x726f (lit 8 x 0x6620726574666120 (lit 8 x 0x6465746e61772073 (lit 8 x 0x6920656d616e2061 o))) else
  if c == 14 then lit 8 x 0x726f66 (lit 8 x 0x2072657466612064 (lit 8 x 0x65746e6177207369 (lit 8 x 0x207372657474656c (lit 8 x 0x206c6c616d73206e (lit 8 x 0x6920656d616e2061 o))))) else
  if c == 15 then lit 8 x 0x6f64206572 (lit 8 x 0x6f66656220646574 (lit 8 x 0x6e6177207369203b o)) else
  if c == 16 then lit 8 x 0x676e696e6e696765 (lit 8 x 0x6220737469207475 (lit 8 x 0x6f6874697720656e (lit 8 x 0x6f6420726f206f64 (lit 8 x 0x202c6966202c6573 (lit 8 x 0x6c65202c6e656874 o))))) else
  if c == 17 then lit 8 x 0x65726568206e776f (lit 8 x 0x6e6b20746f6e2073 (lit 8 x 0x69206c6c65687320 (lit 8 x 0x65687420666f2064 (lit 8 x 0x726f772073696874 o)))) else
  if c == 18 then lit 8 x 0x3d20 (lit 8 x 0x65726f6665622064 (lit 8 x 0x65746e6177207369 (lit 8 x 0x207372657474656c (lit 8 x 0x206c6c616d73206e (lit 8 x 0x6920656d616e2061 o))))) else
  if c == 19 then lit 8 x 0x65 (lit 8 x 0x6e6f6c612073646e (lit 8 x 0x617473202e2e3d78 o)) else
  if c == 20 then lit 8 x 0x73646e616d6d6f63 (lit 8 x 0x206f7774206e6565 (lit 8 x 0x7774656220646574 (lit 8 x 0x6e6177207369203b o))) else
  if c == 21 then lit 8 x 0x6d65687420 (lit 8 x 0x737473696c20706c (lit 8 x 0x6568203b6c6f6f74 (lit 8 x 0x2068637573206f6e o))) else
  if c == 22 then lit 8 x 0x7374657320676e69 (lit 8 x 0x68746f6e20746168 (lit 8 x 0x7420656d616e2061 o)) else
  if c == 23 then lit 8 x 0x3f20 (lit 8 x 0x726f202a20646e69 (lit 8 x 0x68656220656c6261 (lit 8 x 0x69726176206f6e20 (lit 8 x 0x646e61202f206f6e o)))) else
  if 255 < c then lit 8 x 0x272e2e27 (lit 8 x 0x20666f2065646973 (lit 8 x 0x6e6920796c6e6f20 (put o (c >>> 8)))) else lit 8 x 0x6465 (lit 8 x 0x746e617720736920 (wish x c o))
-- (a function of its own, with nothing else in it: else nano's proof tool runs out of memory, and the bound for the work memory needs the number here; NANO_WISHES.md)
def all (t : Bytes) : List UInt8 × UInt64 := go 4000 t 4 0 (put [] 0)
-- the tape for the words and signs t, if its tools and names are known and its stars allowed
def tape (x : List UInt8) (v : UInt64) (t : Bytes) : List UInt8 :=
  let (o, e) := all t;
  if e == 8589934592 then put [] 2 else
  if 4294967296 ≤ e then say x (e >>> 32) (put [] 1) else
  if e < len t then say x 16 (put [] 1) else
  if tools (len' o) x o 1 == 0 then say x 21 (put [] 1) else
  if vars (len' o) x v o 1 == 0 then say x 22 (put [] 1) else
  if stars (len' o) o 1 0 == 0 then say x 23 (put [] 1) else o
def m (x : List UInt8) : List UInt8 :=
  let v := ends (len' x) x 0;
  let s := ends (len' x) x v;
  let (t, r) := lex (len' x) x s 0 0 0 [];
  if r == 8589934592 then put [] 2 else
  if r != 0 then say x (r >>> 32) (put [] 1) else
  if len t ≤ lines (len' t) t 0 then put [] 0 else tape x v t
