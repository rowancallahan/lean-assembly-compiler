def f1 (i : Int) : Int := let k := 3 - 5; i + k
def f2 (i : Int) (a : UInt64) : Int := let k := 3 - 5; let w := a >>> 2; if w == 0 then i + k else i
def f3 (i : Int) (a : UInt64) : Int := let k := 3 - 5; let c := (match a with | 0 => a | _ => a); if c == 0 then i + k else i
def f4 (n : Nat) (i : Int) : Int := i + (n - 5)
def f5 (n : Nat) (i : Int) : Int := let k := n - 5; i + k
def f6 (n : Nat) : Int := n - 5
def f7 (n : Nat) (i : Int) : Int := let k := n - 5; k + i * 1
#eval (f1 0, f2 0 1, f2 0 0, f3 0 0, f4 0 0, f5 0 0, f6 0, f7 0 0)
#print f2
#print f3
-- Nat / UInt64: can timing change a value? every accepted program below must agree with "unify, then default"
def u1 (a : UInt64) (n : Nat) : UInt64 := let k := 3 - 5; let c := (match a with | 0 => a | _ => a); if k < 1 then c else a + 1
def u2 (a : UInt64) (n : Nat) : UInt64 := let k := 3 - 5; let w := a >>> 2; if k < 1 then w else a + 1
def u3 (a : UInt64) : UInt64 := let k := 3 - 5; if k < 1 then a else k
#eval (u1 7 0, u2 7 0, u3 7)
