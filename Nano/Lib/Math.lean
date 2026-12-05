-- Nano/Lib/Math: basic math for nano programs, written IN the nano subset (route (a), Testing/notes/PRELUDE_MATH.md).
-- Use: prepend this file to a program (`cat Nano/Lib/Math.lean prog.lean`; the compiler takes no comments, so drop
-- the `--` lines, as Testing/nano/lib/math_diff.py and run_examples.sh do). No prelude or statement change: the
-- program's defs, these included, go through the compiler and the headline theorems like any other program defs.
-- Every def here equals Lean's own definition on every input: Nano/Lib/MathProof.lean.
--   umin umax uabsdiff : min, max, max - min      upow a e : a ^ e.toNat (UInt64.pow, wrapping)
--   ugcd : Nat.gcd     usqrt : Nat.sqrt     ulog2 : UInt64.log2     upopcount, uclz : BitVec.cpop, BitVec.clz
--   umulmod a b m, upowmod a e m : a * b % m, a ^ e % m computed on Nat (no overflow; m = 0 gives Nat's x % 0 = x)
--   uaddmod a b m : (a + b) % m for a, b < m (helper)
-- Subset rules that shaped the code: shifts only by numerals (B2 rejects `v >>> i`), loops only on a Nat fuel
-- argument; names avoid Lean's root names (`min`, `max`) so the file also elaborates as Lean.
def umin (a b : UInt64) : UInt64 := if a < b then a else b
def umax (a b : UInt64) : UInt64 := if a < b then b else a
def uabsdiff (a b : UInt64) : UInt64 := if a < b then b - a else a - b
def upowl : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, e, r => r
  | n + 1, b, e, r => if e == 0 then r else upowl n (b * b) (e >>> 1) (if (e &&& 1) == 1 then r * b else r)
def upow (a e : UInt64) : UInt64 := upowl 64 a e 1
def ugcdl : Nat → UInt64 → UInt64 → UInt64
  | 0, a, b => a
  | n + 1, a, b => if b == 0 then a else ugcdl n b (a % b)
def ugcd (a b : UInt64) : UInt64 := ugcdl 130 a b
def usqrtl : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, v, b, r => r
  | n + 1, v, b, r => if v < (r + b) * (r + b) then usqrtl n v (b >>> 1) r else usqrtl n v (b >>> 1) (r + b)
def usqrt (v : UInt64) : UInt64 := usqrtl 32 v 2147483648 0
def uaddmod (a b m : UInt64) : UInt64 := if a < m - b then a + b else a - (m - b)
def umulmodl : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, a, b, m, r => r
  | n + 1, a, b, m, r => if b == 0 then r else umulmodl n (uaddmod a a m) (b >>> 1) m (if (b &&& 1) == 1 then uaddmod r a m else r)
def umulmod (a b m : UInt64) : UInt64 := if m == 0 then a * b else umulmodl 64 (a % m) b m 0
def upowmodl : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, b, e, m, r => r
  | n + 1, b, e, m, r => if e == 0 then r else upowmodl n (umulmod b b m) (e >>> 1) m (if (e &&& 1) == 1 then umulmod r b m else r)
def upowmod (a e m : UInt64) : UInt64 := if m == 0 then upow a e else upowmodl 64 (a % m) e m (1 % m)
def upopl : Nat → UInt64 → UInt64 → UInt64
  | 0, v, a => a
  | n + 1, v, a => upopl n (v <<< 1) (a + (v >>> 63))
def upopcount (v : UInt64) : UInt64 := upopl 64 v 0
def uclzl : Nat → UInt64 → UInt64 → UInt64
  | 0, v, c => c
  | n + 1, v, c => if (v >>> 63) == 1 then c else uclzl n (v <<< 1) (c + 1)
def uclz (v : UInt64) : UInt64 := uclzl 64 v 0
def ulog2l : Nat → UInt64 → UInt64 → UInt64
  | 0, v, a => a
  | n + 1, v, a => if v < 2 then a else ulog2l n (v >>> 1) (a + 1)
def ulog2 (v : UInt64) : UInt64 := ulog2l 64 v 0
