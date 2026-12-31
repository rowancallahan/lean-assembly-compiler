-- rowStart and bandCellsJ of github.com/rowancallahan/lean-align (624064e, Aligner/mapper/TierHeur.lean; no licence file there, same owner as this repository), unchanged.  From `out` on: input and output for the test
@[inline] def rowStart (K c0s i pa : UInt32) : UInt32 :=
  let SH : UInt32 := 1048576
  let a := if pa > 0 then pa - 1 else 0
  let b := if i + c0s < SH then SH - (i + c0s) else 0
  min K (max a b)

/-- `bandCells` with the skipped cells jumped over (`bandDPg true`; proved `bandDPg true = bandDPg false`:
BandCellsJProof.lean `bandDPg_jump`; Testing/benches/BandCellsAB.lean also checks it on random cases): each row starts at `rowStart` (the cells before it are skipped
by `bandCells`: window column `< 0`, or left of the previous row's live cells), and once a cell is skipped for
lying right of the window, or right of `pb` with `hl`, `e` both `≥ lim`, the rest of the row is skipped too (the
column only grows; a skip sets `hl`, `e` to `INF ≥ lim`), so the row ends there.  Rows `1 … n` (`n` = read
length; `bandCells`' fuel `n (K + 1)` is exactly those rows).  The same cells are written with the same values. -/
def bandCellsJ (X W : @& ByteArray) (K c0s m lim n : UInt32) :
    (fuel : Nat) → (i k hl e pa pb nlo nhi : UInt32) → (H F : Array UInt32) → (tb : ByteArray) →
    Array UInt32 × ByteArray × Bool
  | 0, _, _, _, _, _, _, _, _, H, _, tb => (H, tb, true)
  | f + 1, i, k, hl, e, pa, pb, nlo, nhi, H, F, tb =>
    let INF : UInt32 := 16777216
    let SH : UInt32 := 1048576
    if k == K then
      if nlo == K then (H, tb, false)
      else if i == n then (H, tb, true)
      else bandCellsJ X W K c0s m lim n f (i + 1) (rowStart K c0s (i + 1) nlo) INF INF nlo nhi K 0 H F tb
    else
      let col := i + k + c0s
      if col < SH || k + 1 < pa then
        bandCellsJ X W K c0s m lim n f i (k + 1) INF INF pa pb nlo nhi H F tb
      else if col > SH + m || (k ≥ pb && hl + 8 ≥ lim && e + 2 ≥ lim) then
        bandCellsJ X W K c0s m lim n f i K INF INF pa pb nlo nhi H F tb
      else
        let j := (i - 1) * K + k
        let fa := if k + 1 < pb then H[(j + 1).toNat]! + 8 else INF
        let fb := if k + 1 < pb then F[(j + 1).toNat]! + 2 else INF
        let fx := fb < fa
        let fv := if fx then fb else fa
        let ea := hl + 8
        let eb := e + 2
        let ex := eb < ea
        let ev := if ex then eb else ea
        let d := if col > SH && k < pb then
          H[j.toNat]! + (if X.get! (i - 1).toNat == W.get! (col - SH - 1).toNat then 0 else 4) else INF
        let src : UInt8 := if d ≤ ev && d ≤ fv then 0 else if ev ≤ fv then 1 else 2
        let h := if src == 0 then d else if src == 1 then ev else fv
        let byte := src ||| (if ex then 4 else 0) ||| (if fx then 8 else 0)
        let jc := (j + K).toNat
        if h < lim then
          bandCellsJ X W K c0s m lim n f i (k + 1) h ev pa pb (if nlo == K then k else nlo) (k + 1)
            (H.set! jc h) (F.set! jc fv) (tb.set! jc byte)
        else
          bandCellsJ X W K c0s m lim n f i (k + 1) INF (if ev < lim then ev else INF) pa pb nlo nhi
            H F (tb.set! jc byte)

def out : Nat → UInt64 → Array UInt32 → Bytes → Bytes
  | 0, _, _, o => o
  | n + 1, i, b, o => if i.toNat < b.size then
      let w := b[i.toNat]!
      out n (i + 1) b (o ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]) else o
def copy : Nat → List UInt8 → UInt64 → UInt64 → ByteArray → ByteArray
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then copy n x (i + 1) e (o.push (rd x i).toUInt8) else o
def zeros : Nat → ByteArray → ByteArray
  | 0, o => o
  | n + 1, o => zeros n (o.push 0)
/-- the input: the lengths of the two strings, the column offset, K, lim, n, the last three also beyond what fits; then the strings, letters 0 to 3 -/
def m (x : List UInt8) : List UInt8 :=
  let n := rd x 0
  let w := rd x 1
  let c := (1048578 - rd x 2).toUInt32
  let K := (rd x 3).toUInt32
  let l := (rd x 4).toUInt32
  let e := (rd x 5).toUInt32
  let (h, t, r) := bandCellsJ (copy 256 x 6 (6 + n) ByteArray.empty) (copy 256 x (6 + n) (6 + n + w) ByteArray.empty) K c w.toUInt32 l e 400 1 (rowStart K c 1 0) 16777216 16777216 0 K K 0 (Array.replicate 100 0) (Array.replicate 100 16777216) (zeros 100 ByteArray.empty)
  put (out 100 0 h []) (if r then 1 else 0) ++ t.toList
