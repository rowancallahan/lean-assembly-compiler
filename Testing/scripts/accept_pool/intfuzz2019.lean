def nano_push : Nat → Buf → Buf
  | 0, v1 => v1
  | n + 1, v1 => nano_push n (bpush v1 0)

def nano_trap (v : UInt64) : UInt64 :=
  bsize (nano_push 2097153 bnew)

def nano_nmul (v : UInt64) (v1 : UInt64) : UInt64 :=
  if v ||| v1 < 4294967296 then
    v * v1
  else if v == 0 then 0 else let v2 := v * v1; if v2 / v == v1 then v2 else nano_trap v2

def nano_iabs (v : UInt64) : UInt64 :=
  if v < 9223372036854775808 then v else 0 - v

def nano_ipos (v : UInt64) : UInt64 :=
  if v < 9223372036854775808 then v else nano_trap v

def nano_imin (v : UInt64) : UInt64 :=
  if 9223372036854775808 < v then nano_trap v else 0 - v

def nano_iadd (v : UInt64) (v1 : UInt64) : UInt64 :=
  let v2 := v + v1;
  if v1 < 9223372036854775808 then
    if v2 + 9223372036854775808 < v + 9223372036854775808 then nano_trap v2 else v2
  else if v2 + 9223372036854775808 < v + 9223372036854775808 then v2 else nano_trap v2

def nano_isub (v : UInt64) (v1 : UInt64) : UInt64 :=
  let v2 := v - v1;
  if v1 < 9223372036854775808 then
    if v + 9223372036854775808 < v2 + 9223372036854775808 then nano_trap v2 else v2
  else if v + 9223372036854775808 < v2 + 9223372036854775808 then v2 else nano_trap v2

def nano_imul (v : UInt64) (v1 : UInt64) : UInt64 :=
  let v2 := nano_nmul (nano_iabs v) (nano_iabs v1);
  if v < 9223372036854775808 then
    if v1 < 9223372036854775808 then nano_ipos v2 else nano_imin v2
  else if v1 < 9223372036854775808 then nano_imin v2 else nano_ipos v2

def nano_idiv (v : UInt64) (v1 : UInt64) : UInt64 :=
  if v1 == 0 then
    0
  else if v < 9223372036854775808 then
    if v1 < 9223372036854775808 then v / v1 else 0 - v / (0 - v1)
  else
    let v2 := (0 - v - 1) / nano_iabs v1 + 1;
    if v1 < 9223372036854775808 then 0 - v2 else nano_ipos v2

def nano_imod (v : UInt64) (v1 : UInt64) : UInt64 :=
  if v1 == 0 then
    v
  else
    let v2 := nano_iabs v1;
    if v < 9223372036854775808 then v % v2 else v2 - 1 - (0 - v - 1) % v2

def nano_itonat (v : UInt64) : UInt64 :=
  if v < 9223372036854775808 then v else 0

def nano_lit (a : UInt64) : UInt64 :=
  a

def pick (c : UInt64) (d : UInt64) : UInt64 :=
  if c < 60 + 0 then
    nano_isub (nano_ipos d) 128
  else if c < 110 + 0 then
    nano_isub 9223372036854775807 (nano_ipos d)
  else if c < 160 + 0 then
    nano_iadd (nano_ipos d) 9223372036854775808
  else if c < 200 + 0 then
    nano_isub 3037000499 (nano_imod (nano_ipos d) 4)
  else nano_isub (nano_imul (nano_ipos d) 36028797018963968) 4611686018427387904

def nano_id0 (a : UInt64) : UInt64 :=
  let b := a;
  b

def m (s : List UInt8) : List UInt8 :=
  let u := pick (rd s (nano_lit 0)) (rd s (nano_lit 1));
  let w := pick (rd s (nano_lit 2)) (rd s (nano_lit 3));
  let z := pick (rd s (nano_lit 4)) (rd s (nano_lit 5));
  let e0 := nano_id0 (let h := nano_lit (if nano_isub u z + 9223372036854775808 < nano_imod z u + 9223372036854775808 then nano_isub u z else nano_imod z u); if h + 9223372036854775808 < w + 9223372036854775808 then nano_isub u (nano_imul (nano_imul z z) (nano_isub w w)) else nano_isub (nano_iadd (nano_iadd (nano_isub (nano_lit 9223372036854775807) z) z) (nano_isub (nano_lit 0) u)) (nano_isub (nano_lit 0) u));
  let n0 := nano_iabs e0 + nano_lit 0;
  let h := nano_lit (if e0 + 9223372036854775808 < nano_lit 0 + 9223372036854775808 then nano_lit 1 else nano_lit 0);
  let h1 := put [] h;
  let h2 := put h1 (nano_lit n0 >>> nano_lit 0);
  let h3 := put h2 (nano_lit n0 >>> nano_lit 8);
  let h4 := put h3 (nano_lit n0 >>> nano_lit 16);
  let h5 := put h4 (nano_lit n0 >>> nano_lit 24);
  let h6 := put h5 (nano_lit n0 >>> nano_lit 32);
  let h7 := put h6 (nano_lit n0 >>> nano_lit 40);
  let h8 := put h7 (nano_lit n0 >>> nano_lit 48);
  put h8 (nano_lit n0 >>> nano_lit 56)
