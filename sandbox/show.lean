-- SPDX-License-Identifier: GPL-2.0-only
-- show: text for the firmware: letters of 2 bytes, low one first, and a 0 at the end. Input: a number k of 8 bytes, a number n of 8 bytes, bytes.
-- k 0: the bytes, as a program gave them: what is not a visible letter is written \xNN, a backslash is written twice. Else the text number k of the system (17: and n). 18: a step back
-- stdin: yes
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (if s &&& 255 == 10 then put (put (put (put o 13) 0) 10) 0 else put (put o (s &&& 255)) 0)
def dec : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, a, o => o
  | n + 1, x, a, o => if a < 10 then put (put o (48 + a)) 0 else put (put (dec n x (a / 10) o) (48 + a % 10)) 0
-- texts: made by texts.py
-- '$ '
def t1 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x2024 o
-- 'sandbox: type `r:1 w:2 NAME WORDS`. r: and w: a partition or blocks (100-199) that NAME may read, may write. Ctrl-C stops it\n'
def t2 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa74692073 (lit 8 x 0x706f747320432d6c (lit 8 x 0x727443202e657469 (lit 8 x 0x72772079616d202c (lit 8 x 0x646165722079616d (lit 8 x 0x20454d414e207461 (lit 8 x 0x687420293939312d (lit 8 x 0x3030312820736b63 (lit 8 x 0x6f6c6220726f206e (lit 8 x 0x6f69746974726170 (lit 8 x 0x2061203a7720646e (lit 8 x 0x61203a72202e6053 (lit 8 x 0x44524f5720454d41 (lit 8 x 0x4e20323a7720313a (lit 8 x 0x7260206570797420 (lit 8 x 0x3a786f62646e6173 o)))))))))))))))
-- 'a right is r: or w: and a partition 1 to 4 or two blocks like 100-199 on this disk, at most 8 of each\n'
def t3 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6863616520 (lit 8 x 0x666f20382074736f (lit 8 x 0x6d207461202c6b73 (lit 8 x 0x6964207369687420 (lit 8 x 0x6e6f203939312d30 (lit 8 x 0x303120656b696c20 (lit 8 x 0x736b636f6c62206f (lit 8 x 0x777420726f203420 (lit 8 x 0x6f742031206e6f69 (lit 8 x 0x7469747261702061 (lit 8 x 0x20646e61203a7720 (lit 8 x 0x726f203a72207369 (lit 8 x 0x2074686769722061 o))))))))))))
-- 'no such file: a name in the first directory of partition 1\n'
def t4 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa3120 (lit 8 x 0x6e6f697469747261 (lit 8 x 0x7020666f2079726f (lit 8 x 0x7463657269642074 (lit 8 x 0x7372696620656874 (lit 8 x 0x206e6920656d616e (lit 8 x 0x2061203a656c6966 (lit 8 x 0x2068637573206f6e o)))))))
-- 'this file is too long for a program\n'
def t5 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6d6172 (lit 8 x 0x676f727020612072 (lit 8 x 0x6f6620676e6f6c20 (lit 8 x 0x6f6f742073692065 (lit 8 x 0x6c69662073696874 o))))
-- 'this file is empty\n'
def t23 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa7974 (lit 8 x 0x706d652073692065 (lit 8 x 0x6c69662073696874 o))
-- 'the keyboard does not stop: the program may get keys that were typed before\n'
def t24 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa65726f (lit 8 x 0x6665622064657079 (lit 8 x 0x7420657265772074 (lit 8 x 0x616874207379656b (lit 8 x 0x207465672079616d (lit 8 x 0x206d6172676f7270 (lit 8 x 0x20656874203a706f (lit 8 x 0x747320746f6e2073 (lit 8 x 0x656f64206472616f (lit 8 x 0x6279656b20656874 o)))))))))
-- 'a name has up to 8 letters, and up to 3 behind a dot\n'
def t6 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa746f6420 (lit 8 x 0x6120646e69686562 (lit 8 x 0x2033206f74207075 (lit 8 x 0x20646e61202c7372 (lit 8 x 0x657474656c203820 (lit 8 x 0x6f74207075207361 (lit 8 x 0x6820656d616e2061 o))))))
-- 'refused: more than the limits of this disk allow\n'
def t7 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa (lit 8 x 0x776f6c6c61206b73 (lit 8 x 0x6964207369687420 (lit 8 x 0x666f207374696d69 (lit 8 x 0x6c20656874206e61 (lit 8 x 0x68742065726f6d20 (lit 8 x 0x3a64657375666572 o))))))
-- 'block 1 has no good table of limits\n'
def t19 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa737469 (lit 8 x 0x6d696c20666f2065 (lit 8 x 0x6c62617420646f6f (lit 8 x 0x67206f6e20736168 (lit 8 x 0x2031206b636f6c62 o))))
-- 'stopped: time is over\n'
def t8 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa7265766f20 (lit 8 x 0x736920656d697420 (lit 8 x 0x3a646570706f7473 o))
-- 'stopped by Ctrl-C\n'
def t9 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa43 (lit 8 x 0x2d6c727443207962 (lit 8 x 0x20646570706f7473 o))
-- 'stopped: it read what it may not read\n'
def t10 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6461657220 (lit 8 x 0x746f6e2079616d20 (lit 8 x 0x7469207461687720 (lit 8 x 0x6461657220746920 (lit 8 x 0x3a646570706f7473 o))))
-- 'stopped: it wrote what it may not write\n'
def t11 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa65746972772074 (lit 8 x 0x6f6e2079616d2074 (lit 8 x 0x6920746168772065 (lit 8 x 0x746f727720746920 (lit 8 x 0x3a646570706f7473 o))))
-- 'stopped: it jumped where there is no code\n'
def t12 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa65 (lit 8 x 0x646f63206f6e2073 (lit 8 x 0x6920657265687420 (lit 8 x 0x6572656877206465 (lit 8 x 0x706d756a20746920 (lit 8 x 0x3a646570706f7473 o)))))
-- 'stopped: a forbidden instruction or address\n'
def t13 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa737365 (lit 8 x 0x7264646120726f20 (lit 8 x 0x6e6f697463757274 (lit 8 x 0x736e69206e656464 (lit 8 x 0x6962726f66206120 (lit 8 x 0x3a646570706f7473 o)))))
-- 'stopped: no such instruction\n'
def t14 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6e6f6974 (lit 8 x 0x63757274736e6920 (lit 8 x 0x68637573206f6e20 (lit 8 x 0x3a646570706f7473 o)))
-- 'stopped: a division\n'
def t15 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6e6f69 (lit 8 x 0x7369766964206120 (lit 8 x 0x3a646570706f7473 o))
-- 'stopped: another trap\n'
def t16 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa7061727420 (lit 8 x 0x726568746f6e6120 (lit 8 x 0x3a646570706f7473 o))
-- 'status '
def t17 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x20737574617473 o
-- 'the disk did not say that all is written: a power cut may still damage it\n'
def t22 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa74 (lit 8 x 0x69206567616d6164 (lit 8 x 0x206c6c6974732079 (lit 8 x 0x616d207475632072 (lit 8 x 0x65776f702061203a (lit 8 x 0x6e65747469727720 (lit 8 x 0x7369206c6c612074 (lit 8 x 0x6168742079617320 (lit 8 x 0x746f6e2064696420 (lit 8 x 0x6b73696420656874 o)))))))))
-- 'refused: w: must be whole sectors of this disk; blocks in a sector: '
def t21 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x203a726f (lit 8 x 0x746365732061206e (lit 8 x 0x6920736b636f6c62 (lit 8 x 0x203b6b7369642073 (lit 8 x 0x69687420666f2073 (lit 8 x 0x726f746365732065 (lit 8 x 0x6c6f687720656220 (lit 8 x 0x7473756d203a7720 (lit 8 x 0x3a64657375666572 o))))))))
-- 'old IDE: read only, and a read error may show as zeros\n'
def t20 (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa736f72657a20 (lit 8 x 0x736120776f687320 (lit 8 x 0x79616d20726f7272 (lit 8 x 0x6520646165722061 (lit 8 x 0x20646e61202c796c (lit 8 x 0x6e6f206461657220 (lit 8 x 0x3a45444920646c6f o))))))
def text (x : List UInt8) (k : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 1 then t1 x o else
  if k == 2 then t2 x o else
  if k == 3 then t3 x o else
  if k == 4 then t4 x o else
  if k == 5 then t5 x o else
  if k == 23 then t23 x o else
  if k == 24 then t24 x o else
  if k == 6 then t6 x o else
  if k == 7 then t7 x o else
  if k == 19 then t19 x o else
  if k == 8 then t8 x o else
  if k == 9 then t9 x o else
  if k == 10 then t10 x o else
  if k == 11 then t11 x o else
  if k == 12 then t12 x o else
  if k == 13 then t13 x o else
  if k == 14 then t14 x o else
  if k == 15 then t15 x o else
  if k == 16 then t16 x o else
  if k == 17 then t17 x o else
  if k == 22 then t22 x o else
  if k == 21 then t21 x o else
  if k == 20 then t20 x o else o
-- end of texts
def hex (x : List UInt8) (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
def one (x : List UInt8) (c : UInt64) (o : List UInt8) : List UInt8 :=
  if c == 10 then put (put (put (put o 13) 0) 10) 0 else if c == 92 then put (put (put (put o 92) 0) 92) 0 else
  if 32 ≤ c && c ≤ 126 then put (put o c) 0 else
  put (put (put (put (put (put (put (put o 92) 0) 120) 0) (hex x (c / 16))) 0) (hex x (c % 16))) 0
def raw : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => if i < len x then raw n x (i + 1) (one x (rd x i) o) else o
def m (x : List UInt8) : List UInt8 :=
  let k := rd x 0;
  put (put (if k == 0 then raw (len' x) x 16 [] else if k == 17 || k == 21 then put (put (put (put (dec 3 x (rd x 8 + rd x 9 * 256) (text x k [])) 13) 0) 10) 0 else
    if k == 18 then put (put (put (put (put (put [] 8) 0) 32) 0) 8) 0 else text x k []) 0) 0
