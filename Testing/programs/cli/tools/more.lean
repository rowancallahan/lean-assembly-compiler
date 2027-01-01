-- more [-ceisu] [-n N] [-p CMD] [-t TAG] [FILE ..]: when it does not write to a terminal: the files one after the other,
-- unchanged; stdin if there is none. -s: empty lines in a row become one. The other options are for a terminal.
-- lib: Text Args Opts Files
-- stdin: no
-- args: count
-- files: after = ceisun:p:t:
-- status: first
-- i .. j - 1 is what is left of a file; the next one starts at j. s is 0 inside a line, 1 at its start, 2 behind an empty line
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, j, s, q, o => o
  | n + 1, x, i, j, s, q, o =>
    if i < j then
      let c : UInt64 := rd x i
      if q != 0 && c == 10 && s == 2 then go n x (i + 1) j 2 q o else
      go n x (i + 1) j (if c != 10 then 0 else if s == 0 then 1 else 2) q (put o c)
    else if j < len x then go n x (j + 4) (j + 4 + size x j) s q o else o
def m (x : List UInt8) : List UInt8 :=
  let e : UInt64 := argsEnd x
  if (optOf x 0x7573696563 0x74706e 0).ops != e then put [] 1 else
  go 1099511627776 x e e 1 ((optOf x 0x7573696563 0x74706e 115).val) (put [] 0)
