def fg : Nat → List UInt8 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, x, k, i => ( 0 , 0 )
  | n + 1, x, k, i => if i < len x then ( if k < rd x i then ( 1 , i ) else fg n x k ( i + 1 ) ) else ( 0 , 0 )

def m ( x : List UInt8 ) : List UInt8 :=
  let ( t , v ) := fg ( len' x ) x 100 0 ;
  if t == 1 then put ( put [ ] 1 ) v else put [ ] 0
