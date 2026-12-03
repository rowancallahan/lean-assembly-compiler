def zs : Nat → Buf → UInt64 → Buf
  | 0, b, k => b
  | n + 1, b, k => if k == 0 then b else zs n ( bpush b 0 ) ( k - 1 )

def csz ( c : UInt64 ) : UInt64 :=
  if c == 0 then 2 else if c == 1 then 4 else if c == 2 then 8 else if c == 3 then 16
  else if c == 4 then 32 else if c == 5 then 64 else if c == 6 then 128 else 256

def ainit ( u : UInt64 ) : Buf := zs 16 bnew ( 9 + u )

def alloc ( h : Buf ) ( c : UInt64 ) : Buf × UInt64 :=
  let hd := bget h c ;
  if hd == 0 then
    let top := bsize h ;
    let h1 := bpush h c ;
    ( zs 300 h1 ( csz c ) , top )
  else
    let nx := bget h ( hd + 1 ) ;
    ( bset h c nx , hd )

def afree ( h : Buf ) ( a : UInt64 ) : Buf :=
  let c := bget h a ;
  let hd := bget h c ;
  let h1 := bset h ( a + 1 ) hd ;
  bset h1 c a

def m ( x : List UInt8 ) : List UInt8 :=
  let h0 := ainit 0 ;
  let ( h1 , a1 ) := alloc h0 ( rd x 0 ) ;
  let ( h2 , a2 ) := alloc h1 ( rd x 0 ) ;
  let ( h3 , a3 ) := alloc h2 ( rd x 1 ) ;
  let h4 := afree h3 a1 ;
  let h5 := afree h4 a3 ;
  let ( h6 , a4 ) := alloc h5 ( rd x 0 ) ;
  let ( h7 , a5 ) := alloc h6 ( rd x 1 ) ;
  let ( h8 , a6 ) := alloc h7 ( rd x 0 ) ;
  let s := bsize h8 ;
  put ( put ( put ( put ( put ( put ( put [ ] a1 ) a2 ) a3 ) a4 ) a5 ) a6 ) s
