namespace P1
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | fuel + 1, n, r => if (r + 1) * (r + 1) ≤ n then isqrtAux fuel n (r + 1) else r
def isqrt (n : Nat) : Nat := isqrtAux n n 0
end P1
namespace P2
def collatz : Nat → Nat → Nat → Nat
  | 0, _, steps => steps
  | fuel + 1, n, steps =>
    if n ≤ 1 then steps
    else if n % 2 = 0 then collatz fuel (n / 2) (steps + 1)
    else collatz fuel (3 * n + 1) (steps + 1)
def collatzLen (n : Nat) : Nat := collatz 1000 n 0
end P2
namespace P3
def digitSum (fuel n : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | f + 1 => if n = 0 then 0 else n % 10 + digitSum f (n / 10)
end P3
namespace P4
def powMod (b e m : Nat) : Nat :=
  match e with
  | 0 => 1 % m
  | e + 1 => b * powMod b e m % m
end P4
namespace P5
def divides (d n : Nat) : Bool := n % d == 0
def isPrimeFrom : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, d, n => if d * d > n then true else if divides d n then false else isPrimeFrom fuel (d + 1) n
def isPrime (n : Nat) : Bool := n ≥ 2 && isPrimeFrom n 2 n
end P5
namespace P6
def triangle (n : Nat) : Nat := n * (n + 1) / 2
def isTriangle (n : Nat) : Bool := (List.range (n + 1)).any fun k => triangle k == n
end P6
namespace P7
def clampSub (a b lo : Nat) : Nat := max lo (a - b)
def dist (a b : Nat) : Nat := if a < b then b - a else a - b
def score (a b : Nat) : Nat := let d := dist a b; if d ≤ 3 then 10 - d else clampSub 10 d 1
end P7
namespace P8
def leap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if leap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31
end P8
namespace P9
def sumTo (n : Nat) (f : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    s := s + i * f
  return s
end P9
namespace P10
def bits : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => if (n + 1) % 2 = 1 then acc + 1 else acc
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b
def pages (items perPage : Nat) : Nat := if perPage = 0 then 0 else ceilDiv items perPage
def change (cents : Nat) : Nat :=
  let q := cents / 25
  let r := cents % 25
  let d := r / 10
  let r := r % 10
  let n := r / 5
  q + d + n + r % 5
end P10
#eval (P1.isqrt 99, P2.collatzLen 27, P3.digitSum 20 98765, P4.powMod 3 20 1000, P5.isPrime 97, P6.isTriangle 15, P7.score 4 9, P8.daysInMonth 1900 2, P9.sumTo 10 3, P10.change 94)
