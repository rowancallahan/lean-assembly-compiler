-- keys: what is typed. Input: the state (a byte), then scan codes of set 1, as the i8042 controller gives them. Output: the characters, then the new state.
-- stdin: yes
-- the state's bits: 1 left shift, 2 right shift, 4 left control, 8 right control, 16 caps lock, 32 its key is down; 64: after E0; 128, 192: two more, one more byte of the pause key
-- eight keys in a word, the first one lowest: without and with shift
def pl (i : UInt64) : UInt64 :=
  if i == 0 then 0x3635343332311B00 else if i == 1 then 0x09083D2D30393837 else if i == 2 then 0x6975797472657771 else
  if i == 3 then 0x7361000D5D5B706F else if i == 4 then 0x3B6C6B6A68676664 else if i == 5 then 0x7663787A5C006027 else
  if i == 6 then 0x2A002F2E2C6D6E62 else if i == 7 then 0x0000000000002000 else if i == 8 then 0x3700000000000000 else
  if i == 9 then 0x312B3635342D3938 else if i == 10 then 0x005C00002E303332 else 0
def sh (i : UInt64) : UInt64 :=
  if i == 0 then 0x5E25242340211B00 else if i == 1 then 0x09082B5F29282A26 else if i == 2 then 0x4955595452455751 else
  if i == 3 then 0x5341000D7D7B504F else if i == 4 then 0x3A4C4B4A48474644 else if i == 5 then 0x5643585A7C007E22 else
  if i == 6 then 0x2A003F3E3C4D4E42 else if i == 7 then 0x0000000000002000 else if i == 8 then 0x3700000000000000 else
  if i == 9 then 0x312B3635342D3938 else if i == 10 then 0x007C00002E303332 else 0
def key (c a : UInt64) : UInt64 := ((if a == 0 then pl (c >>> 3) else sh (c >>> 3)) >>> (8 * (c &&& 7))) &&& 255
def abc (k : UInt64) : UInt64 := if 97 <= k && k <= 122 then 1 else 0
-- the character of key c: caps lock is a shift for the letters, control makes a letter 1 to 26. a, l, t: shift, caps lock, control
def chr (c a l t : UInt64) : UInt64 :=
  if abc (key c 0) == 1 then (if t == 1 then key c 0 - 96 else key c (a ^^^ l)) else key c a
def ch (s c : UInt64) : UInt64 :=
  if s >>> 6 == 0 then
    (if c < 128 then chr c (if s &&& 3 == 0 then 0 else 1) (s >>> 4 &&& 1) (if s &&& 12 == 0 then 0 else 1) else 0)
  else if s >>> 6 == 1 then (if c == 28 then 13 else if c == 53 then 47 else 0) else 0
def st (s c : UInt64) : UInt64 :=
  if s >>> 6 == 0 then
    (if c == 0xE0 then s ||| 64 else if c == 0xE1 then s ||| 128 else
     if c == 0x2A then s ||| 1 else if c == 0xAA then s &&& 254 else if c == 0x36 then s ||| 2 else if c == 0xB6 then s &&& 253 else
     if c == 0x1D then s ||| 4 else if c == 0x9D then s &&& 251 else
     if c == 0x3A then (if s &&& 32 == 0 then (s ^^^ 16) ||| 32 else s) else if c == 0xBA then s &&& 223 else s)
  else if s >>> 6 == 1 then (if c == 0x1D then (s &&& 63) ||| 8 else if c == 0x9D then s &&& 55 else s &&& 63)
  else if s >>> 6 == 2 then s ||| 64 else s &&& 63
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, s, o => put o s
  | n + 1, x, i, s, o =>
    if i < len x then (if ch s (rd x i) == 0 then go n x (i + 1) (st s (rd x i)) o else go n x (i + 1) (st s (rd x i)) (put o (ch s (rd x i)))) else put o s
def m (x : List UInt8) : List UInt8 := go (len' x) x 1 (rd x 0) []
