-- `match` on a literal where the value is computed with a big number (the kernel once tried to count to it), and with a closed operation in it
def f (a : UInt64) : UInt64 :=
  match a - 2 % a * 9223372036854775808 with
  | 18446744073709551615 => 256 + 65535
  | 256 => if a == 9223372036854775808 then a else a % 7
  | 3 | 1 => 4294967295 * a
  | p => p ||| 255

def g (a b : UInt64) : UInt64 := match (7 * 7) / (a * 1099511628211), b with
  | 0, 1 => a
  | 0, _ => 5
  | _, k => k

def m (x : List UInt8) : List UInt8 := put (put [] (f (rd x 0))) (g (rd x 0) (rd x 1))
