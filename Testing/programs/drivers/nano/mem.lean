-- mem: the free memory. Input: the size of an entry (2 bytes, low one first) and the firmware's memory map (UEFI 2.10, 7.2, EFI_MEMORY_DESCRIPTOR), as it is.
-- Output: ranges of pages of 4 KiB, 16 bytes each: first page and the page after the last one, high byte first. Sorted, with a gap between any two. Free is what an entry of type 7 covers and no entry of another type.
-- stdin: yes
def l2 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256
def l4 (x : List UInt8) (p : UInt64) : UInt64 := l2 x p + l2 x (p + 2) * 65536
def l8 (x : List UInt8) (p : UInt64) : UInt64 := l4 x p + l4 x (p + 4) * 4294967296
-- the entry at p: its first page, and the page after its last one, at most 2^52, where the addresses end
def lo (x : List UInt8) (p : UInt64) : UInt64 := l8 x (p + 8) / 4096
def hi (x : List UInt8) (p : UInt64) : UInt64 := if l8 x (p + 24) < 4503599627370496 - lo x p then lo x p + l8 x (p + 24) else 4503599627370496
def mi (c a b : UInt64) : UInt64 := if c < b then (if b < a then b else a) else a
-- the next place after page c where an entry begins or ends; a if there is none. d: the size of an entry
def nb : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, d, c, p, a => a
  | n + 1, x, d, c, p, a => if p + d <= len x then nb n x d c (p + d) (mi c (mi c a (lo x p)) (hi x p)) else a
-- 1 if page c is free. u: 1 if a usable entry covers it
def fr : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, d, c, p, u => u
  | n + 1, x, d, c, p, u =>
    if p + d <= len x then
      (if c < lo x p then fr n x d c (p + d) u else if c < hi x p then (if l4 x p == 7 then fr n x d c (p + d) 1 else 0) else fr n x d c (p + d) u)
    else u
def p8 (x : List UInt8) (o : List UInt8) (a : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put o (a >>> 56)) (a >>> 48)) (a >>> 40)) (a >>> 32)) (a >>> 24)) (a >>> 16)) (a >>> 8)) a
def out (x : List UInt8) (o : List UInt8) (s c : UInt64) : List UInt8 := if s < c then p8 x (p8 x o s) c else o
-- from place to place; the pages s to c - 1 are free and not written yet
def go : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, d, s, c, o => out x o s c
  | n + 1, x, d, s, c, o =>
    let b := nb (len' x) x d c 2 0xFFFFFFFFFFFFFFFF;
    if b == 0xFFFFFFFFFFFFFFFF then out x o s c else
    if fr (len' x) x d c 2 0 == 1 then go n x d s b o else go n x d b b (out x o s c)
def m (x : List UInt8) : List UInt8 := if l2 x 0 < 32 then [] else go (len' x) x (l2 x 0) 0 0 []
