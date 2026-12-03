def addk : Nat → Buf → UInt64 → UInt64 → Buf
  | 0, b, i, k => b
  | n + 1, b, i, k => if i < bsize b then addk n ( bset b i ( bget b i + k ) ) ( i + 1 ) k else b

def ld : Nat → List UInt8 → Buf → UInt64 → Buf
  | 0, x, b, i => b
  | n + 1, x, b, i => if i < len x then ld n x ( bpush b ( rd x i ) ) ( i + 1 ) else b

def m ( x : List UInt8 ) : List UInt8 :=
  let b := ld ( len' x ) x bnew 0 ;
  let c := addk ( len' x ) b 0 3 ;
  put ( put ( put ( put [ ] ( bget c 0 ) ) ( bget c 1 ) ) ( bget c 2 ) ) ( bget c 3 )
