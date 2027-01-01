-- iconv [-cs] [-f LATIN1] [-t UTF-8|LATIN1] < FILE: a name left out is that of the C locale, here LATIN1. -c and -s change
-- nothing: every byte is LATIN1. -l: the two names.
-- lib: Text Args Opts Lit Say
-- stdin: yes
-- args: count
-- status: first
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o =>
    if !(i < e) then o else go n x (i + 1) e (if rd x i < 128 then put o (rd x i) else put (put o (192 + rd x i / 64)) (128 + rd x i % 64))
def m (x : List UInt8) : List UInt8 :=
  let b : UInt64 := argsEnd x
  if (optOf x 0x6c7363 0x7466 0).ops != b then put [] 1 else
  if (optOf x 0x6c7363 0x7466 108).val != 0 then say 8 x 0x0a382d465455 (say 8 x 0x0a314e4954414c (put [] 0)) else
  let f : UInt64 := (optOf x 0x6c7363 0x7466 102).val
  let t : UInt64 := (optOf x 0x6c7363 0x7466 116).val
  if f != 0 && isArg 8 x f 0x314e4954414c != 1 then put [] 1 else
  if t == 0 || isArg 8 x t 0x314e4954414c == 1 then copy (len' x) x b (len x) (put [] 0) else
  if isArg 8 x t 0x382d465455 == 1 then go (len' x) x b (len x) (put [] 0) else put [] 1
