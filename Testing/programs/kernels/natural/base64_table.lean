-- base64_table: base64 with the alphabet as a string.
-- of: base64
-- wanted: #11 `String` literal as a lookup table (#7 `ByteArray` index)
def ch (v : UInt64) : UInt64 :=
  ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8.get! v.toNat).toUInt64
def b64 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o =>
    if i < len x then
      let t := (rd x i <<< 16) ||| (rd x (i + 1) <<< 8) ||| rd x (i + 2);
      let p := put (put o (ch (t >>> 18))) (ch ((t >>> 12) &&& 63));
      if len x < i + 2 then put (put p 61) 61
      else if len x < i + 3 then put (put p (ch ((t >>> 6) &&& 63))) 61
      else b64 n x (i + 3) (put (put p (ch ((t >>> 6) &&& 63))) (ch (t &&& 63)))
    else o
def m (x : List UInt8) : List UInt8 := b64 (len' x) x 0 []
