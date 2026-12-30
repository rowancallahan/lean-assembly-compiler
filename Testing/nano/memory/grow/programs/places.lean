structure St where
  a : Buf
  n : UInt64
  b : Buf
def cp : Nat → Buf → UInt64 → Buf → Buf
  | 0, a, i, o => o
  | n + 1, a, i, o => if i < bsize a then cp n a (i + 1) (bpush o (bget a i)) else o
def two : Nat → UInt64 → Buf → Buf → Buf × Buf
  | 0, i, a, b => (a, b)
  | n + 1, i, a, b => if i % 3 == 0 then two n (i + 1) (bpush a i) b else two n (i + 1) a (bpush b (i * i))
def st : Nat → St → St
  | 0, s => s
  | n + 1, s => if s.n % 2 == 1 then st n ⟨bpush s.a (bsize s.b), s.n + 1, s.b⟩ else st n ⟨s.a, s.n + 1, bpush (bpush s.b (s.n * 5)) (bget s.a 0)⟩
def nest (a : Buf) (i : UInt64) : Buf := let n := bsize a; bpush (bpush (if i % 2 == 0 then bpush a 1 else a) n) (let t := bpush (bpush (bpush (bpush (bpush bnew 1) 2) 3) i) 5; bget t 4 + bget t 3)
def nl : Nat → UInt64 → Buf → Buf
  | 0, i, a => a
  | n + 1, i, a => nl n (i + 1) (nest a i)
def old : Nat → UInt64 → Buf → Buf → Buf → Buf
  | 0, i, a, b, c => cp 5000 c 0 (cp 5000 b 0 a)
  | n + 1, i, a, b, c => old n (i + 1) (bpush a i) (if i % 4 == 0 then bpush b (i + 1000) else b) (if i % 5 == 2 then bnew else bpush c (i + 2000))
def sho : Nat → Buf → UInt64 → Bytes → Bytes
  | 0, a, i, o => o
  | n + 1, a, i, o => if i < bsize a then sho n a (i + 1) (put (put o (bget a i)) (bget a i >>> 8)) else put o 255
def m (x : List UInt8) : List UInt8 :=
  let k := rd x 0;
  let (a, b) := two (len' x) k bnew bnew;
  let s := st (len' x) ⟨bpush bnew k, k, bnew⟩;
  let c := cp 5000 a 0 bnew;
  let o := sho 5000 (nl (len' x) k bnew) 0 [];
  let q := sho 5000 (old (len' x) k bnew bnew bnew) 0 (sho 5000 b 0 (sho 5000 c 0 o));
  sho 5000 s.b 0 (sho 5000 s.a 0 (sho 5000 a 0 q))
