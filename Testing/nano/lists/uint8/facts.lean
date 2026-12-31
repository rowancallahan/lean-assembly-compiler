def B := (List.range 256).map UInt8.ofNat
def chk (n : String) (f : UInt8 → UInt8 → UInt8) (g : UInt64 → UInt64 → UInt64) : IO Unit := do
  let bad := (B.flatMap fun a => (B.filter fun b => (f a b).toUInt64 != g a.toUInt64 b.toUInt64).map fun b => (a, b))
  IO.println s!"{n}: {bad.length} differ {bad.take 3}"
def chkp (n : String) (f : UInt8 → UInt8 → Bool) (g : UInt64 → UInt64 → Bool) : IO Unit := do
  IO.println s!"{n}: {(B.flatMap fun a => B.filter fun b => f a b != g a.toUInt64 b.toUInt64).length} differ"
#eval do
  chk "+ mask" (·+·) (fun a b => (a+b) &&& 255)
  chk "- mask" (·-·) (fun a b => (a-b) &&& 255)
  chk "* mask" (·*·) (fun a b => (a*b) &&& 255)
  chk "/ none" (·/·) (·/·)
  chk "% none" (·%·) (·%·)
  chk "&&& none" (·&&&·) (·&&&·)
  chk "||| none" (·|||·) (·|||·)
  chk "^^^ none" (·^^^·) (·^^^·)
  chk "<<< mask, amount as it is" (·<<<·) (fun a b => (a<<<b) &&& 255)
  chk "<<< mask, amount % 8" (·<<<·) (fun a b => (a<<<(b &&& 7)) &&& 255)
  chk ">>> amount as it is" (·>>>·) (·>>>·)
  chk ">>> amount % 8" (·>>>·) (fun a b => a>>>(b &&& 7))
  chkp "<" (·<·) (·<·)
  chkp "≤" (·≤·) (·≤·)
  chkp "==" (·==·) (·==·)
  IO.println s!"~~~ {(B.filter fun (a : UInt8) => (~~~a : UInt8).toUInt64 != a.toUInt64 ^^^ 255).length} neg {(B.filter fun (a : UInt8) => (-a : UInt8).toUInt64 != (0 - a.toUInt64) &&& 255).length}"
  IO.println s!"literals {(300 : UInt8)} {(256 : UInt8)} {((5 : UInt8) <<< (9 : UInt8))} {(200 + 100 : UInt8)} toUInt8 {(300 : UInt64).toUInt8} min {min (3 : UInt8) 2}"
