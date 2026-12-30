/- Nano/Lexer/Str: constant texts, the first rewriting step (specification: `StrSpec.strs`; proof: StrSound.lean).  Testing/notes/TEXTS.md.
The constant words (`t260`: 7 in a number, 9 bits each) are StrSpec's PRE, MID, .. -/
import Nano.Lexer.Dsg
set_option linter.unusedVariables false
namespace C

-- PRE: the defs of `"b` and `"w`, `inductive "T where`
def i10 (o : Buf) : Buf := t260 2 54272 (t260 7 1513246995768727040 (t260 7 1999634382742150657 (t260 7 252208451218309120 (t260 7 4101 (t260 7 3448141747854345 (t260 7 3905535900916224 (t260 7 1999634381023216142 (t260 7 0 (t260 7 144291123089916929 (t260 7 252518253379984386 (t260 7 234194808623071330 (t260 7 18506979718725632 (t260 7 550426952705 (t260 7 612525696975166977 (t260 7 252272841259221518 (t260 7 3412954691141632 (t260 7 2099712 (t260 7 1765448574901424640 (t260 7 1999634381268077605 (t260 7 144361685912700929 (t260 7 252208382498832482 (t260 7 18506992738114566 (t260 7 126242076839641614 (t260 7 108094568817754638 (t260 7 18260704549411840 (t260 7 1999634386635984384 (t260 7 8 (t260 7 91092354773294086 (t260 7 3870351528346625 (t260 7 612525700330610177 (t260 7 253362663411679232 (t260 7 677118067 (t260 7 18509181292174849 (t260 7 252729360149388303 (t260 7 0 (t260 7 18191007593529870 (t260 7 324266801170490880 (t260 7 1999634383010588161 (t260 7 252729344714080256 (t260 7 675826725 (t260 7 306386680787781128 (t260 7 3448141747854337 o))))))))))))))))))))))))))))))))))))))))))
-- MID: the def of `"i`, the head of `"p`
def i11 (o : Buf) : Buf := t260 6 7146990207593 (t260 7 22201409386636801 (t260 7 252208726118498932 (t260 7 21427365951577097 (t260 7 685849515822983169 (t260 7 612525696840951297 (t260 7 252413166940586095 (t260 7 18507392064946722 (t260 7 18507048468349454 (t260 7 162135359164514830 (t260 7 144361489955046401 (t260 7 252483069544766470 (t260 7 3694432352476161 o))))))))))))
-- the end of the token at i (0: none); a text is one token
def i12 (t : Buf) (i : UInt64) : UInt64 := if bget t i == 88 then t1 16777216 t (i + 1) else t0 t i
-- 1: a text, `String` or `puts` occurs from i on
def i13 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if i < bsize t then
      let c := bget t i;
      let e := t0 t i;
      if c == 88 then 1 else if c == 89 then 1 else if c == 122 then 1 else if e == 0 then 0 else i13 n t e
    else 0
-- the end of the opening scope lines (0: none)
def i14 : Nat → Buf → UInt64 → UInt64
  | 0, t, i => 0
  | n + 1, t, i =>
    if bget t i == 50 then i14 n t (i + 1)
    else if bget t i == 48 then
      let e := t0 t (i + 1);
      if e == 0 then 0 else if i + 1 < bsize t then i14 n t e else 0
    else i + 1
-- 1 + the number of texts from i on (0: a broken token)
def i15 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, t, i, c => 0
  | n + 1, t, i, c =>
    if i < bsize t then
      let e := i12 t i;
      if e == 0 then 0 else i15 n t e (if bget t i == 88 then c + 1 else c)
    else c
-- the name of the constructor k
def i16 (k : UInt64) (o : Buf) : Buf := t26 (t26 (t26 (t26 (t26 (t26 o 14) 1) 34) 1) (128 + k)) 0
-- `| "k` for the texts k .. l
def i17 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, k, l, o => o
  | n + 1, k, l, o => if k < l then i17 n (k + 1) l (i16 k (t26 o 18)) else o
-- n bytes of the text at p, then zeros: the place after them and the words
def i18 : Nat → Buf → UInt64 → Buf → UInt64 × Buf
  | 0, t, p, o => (p, o)
  | n + 1, t, p, o => if bget t p == 1 then i18 n t (p + 2) (t26 o (bget t (p + 1))) else i18 n t p (t26 o 0)
-- `( "w` for each 32 bytes between p and e
def i27 : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, p, e, o => o
  | n + 1, p, e, o => if p < e then i27 n (p + 64) e (t260 7 4187013561719814 o) else o
-- `a b c d )` for each 32 bytes of the text at p
def i19 : Nat → Buf → UInt64 → Buf → Buf
  | 0, t, p, o => o
  | n + 1, t, p, o =>
    if bget t p == 1 then
      let (p1, o1) := i18 8 t p (t26 o 5);
      let (p2, o2) := i18 8 t p1 (t26 o1 5);
      let (p3, o3) := i18 8 t p2 (t26 o2 5);
      let (p4, o4) := i18 8 t p3 (t26 o3 5);
      i19 n t p4 (t26 o4 7)
    else o
-- the arms: `| ."k => .. o` for the texts from i on
def i20 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, k, o => o
  | n + 1, t, i, k, o =>
    if i < bsize t then
      (if bget t i == 88 then i20 n t (i12 t i) (k + 1) (i19 16777216 t (i + 1) (t260 4 29098510 (i27 16777216 (i + 1) (i12 t i - 1) (t26 (i16 k (t26 (t26 o 18) 108)) 19))))
       else i20 n t (i12 t i) k o)
    else o
-- the program: a text is `( "i "T . "k )`, `String` is `"T`, `puts` is `"p`
def i21 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, t, i, k, o => o
  | n + 1, t, i, k, o =>
    if i < bsize t then
      let c := bget t i;
      if c == 88 then i21 n t (i12 t i) (k + 1) (t26 (i16 k (t260 7 990797690600686094 (t260 7 3694432352476166 o))) 7)
      else i21 n t (i12 t i) k (if c == 89 then t260 6 5772579176974 o else if c == 122 then t260 6 7696724525582 o else t6 16777216 t i (i12 t i) o)
    else o
/-- the step -/
def i22 (t : Buf) : Buf :=
  if i13 16777216 t 0 == 0 then t
  else
    let s := i14 16777216 t 0;
    let l := i15 16777216 t (s - 1) 1;
    if l - 2 < 126 then
      let o := i21 16777216 t (s - 1) 1 (i20 16777216 t (s - 1) 1 (i11 (i17 127 1 l (i10 (t6 16777216 t 0 (s - 1) bnew)))));
      if bsize o < 16777216 then o else bnew
    else bnew

end C
