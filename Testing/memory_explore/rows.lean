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

def wr : Nat → Buf → UInt64 → UInt64 → UInt64 → Buf
  | 0, h, a, i, v => h
  | n + 1, h, a, i, v => if i == 16 then h else wr n ( bset h ( a + 1 + i ) ( v + i ) ) a ( i + 1 ) v

def rows : Nat → Buf → UInt64 → UInt64 → Buf × UInt64
  | 0, h, p, k => ( h , p )
  | n + 1, h, p, k =>
    let ( h1 , a ) := alloc h 3 ;
    let h2 := wr 20 h1 a 0 ( bget h1 ( p + 2 ) + k ) ;
    let h3 := afree h2 p ;
    rows n h3 a ( k + 1 )

def m ( x : List UInt8 ) : List UInt8 :=
  let h0 := ainit 0 ;
  let ( h1 , a0 ) := alloc h0 3 ;
  let ( h2 , last ) := rows 1000 h1 a0 1 ;
  let s := bsize h2 ;
  let v := bget h2 ( last + 2 ) ;
  put ( put ( put ( put [ ] s ) ( s >>> 8 ) ) v ) ( v >>> 8 )
