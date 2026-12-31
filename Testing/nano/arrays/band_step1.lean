-- rowStart and bandCellsJ of github.com/rowancallahan/lean-align (624064e, Aligner/mapper/TierHeur.lean:447 to 502; no licence file there; same owner as this repository) with every line in its place;
-- still replaced: ByteArray, Array UInt32 and their reads and writes (Bytes, Buf, rd, bget, bset), UInt32 and UInt8 (UInt64), Bool in the result (UInt64), .toNat.  Below them: input and output for the test
@[inline] def rowStart (K c0s i pa : UInt64) : UInt64 :=
  let SH : UInt64 := 1048576
  let a := if pa > 0 then pa - 1 else 0
  let b := if i + c0s < SH then SH - (i + c0s) else 0
  min K (max a b)
def bandCellsJ (X W : @& Bytes) (K c0s m lim n : UInt64) :
    (fuel : Nat) → (i k hl e pa pb nlo nhi : UInt64) → (H F : Buf) → (tb : Buf) →
    Buf × Buf × UInt64
  | 0, _, _, _, _, _, _, _, _, H, _, tb => (H, tb, 1)
  | f + 1, i, k, hl, e, pa, pb, nlo, nhi, H, F, tb =>
    let INF : UInt64 := 16777216
    let SH : UInt64 := 1048576
    if k == K then
      if nlo == K then (H, tb, 0)
      else if i == n then (H, tb, 1)
      else bandCellsJ X W K c0s m lim n f (i + 1) (rowStart K c0s (i + 1) nlo) INF INF nlo nhi K 0 H F tb
    else
      let col := i + k + c0s
      if col < SH || k + 1 < pa then
        bandCellsJ X W K c0s m lim n f i (k + 1) INF INF pa pb nlo nhi H F tb
      else if col > SH + m || (k ≥ pb && hl + 8 ≥ lim && e + 2 ≥ lim) then
        bandCellsJ X W K c0s m lim n f i K INF INF pa pb nlo nhi H F tb
      else
        let j := (i - 1) * K + k
        let fa := if k + 1 < pb then bget H (j + 1) + 8 else INF
        let fb := if k + 1 < pb then bget F (j + 1) + 2 else INF
        let fx := fb < fa
        let fv := if fx then fb else fa
        let ea := hl + 8
        let eb := e + 2
        let ex := eb < ea
        let ev := if ex then eb else ea
        let d := if col > SH && k < pb then
          bget H j + (if rd X (i - 1) == rd W (col - SH - 1) then 0 else 4) else INF
        let src : UInt64 := if d ≤ ev && d ≤ fv then 0 else if ev ≤ fv then 1 else 2
        let h := if src == 0 then d else if src == 1 then ev else fv
        let byte := src ||| (if ex then 4 else 0) ||| (if fx then 8 else 0)
        let jc := j + K
        if h < lim then
          bandCellsJ X W K c0s m lim n f i (k + 1) h ev pa pb (if nlo == K then k else nlo) (k + 1)
            (bset H jc h) (bset F jc fv) (bset tb jc byte)
        else
          bandCellsJ X W K c0s m lim n f i (k + 1) INF (if ev < lim then ev else INF) pa pb nlo nhi
            H F (bset tb jc byte)
def fill : Nat → UInt64 → Buf → Buf
  | 0, _, b => b
  | n + 1, v, b => fill n v (bpush b v)
def out3 : Nat → UInt64 → Buf → Bytes → Bytes
  | 0, _, _, o => o
  | n + 1, i, b, o => if i < bsize b then out3 n (i + 1) b (put (put (put (put o (bget b i)) (bget b i >>> 8)) (bget b i >>> 16)) (bget b i >>> 24)) else o
def copy : Nat → List UInt8 → UInt64 → UInt64 → Bytes → Bytes
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then copy n x (i + 1) e (put o (rd x i)) else o
def m (x : List UInt8) : List UInt8 :=
  let n := rd x 0
  let w := rd x 1
  let c := 1048576 - rd x 2
  let (h, t, r) := bandCellsJ (copy 256 x 3 (3 + n) []) (copy 256 x (3 + n) (3 + n + w) []) 15 c w 60 n 65536 1 (rowStart 15 c 1 0) 16777216 16777216 0 15 15 0 (fill 4096 0 bnew) (fill 4096 16777216 bnew) (fill 4096 0 bnew)
  out3 4096 0 t (out3 4096 0 h (put [] r))
