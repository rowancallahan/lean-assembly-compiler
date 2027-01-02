/- written by gen_sparse.py; do not edit -/
import Sparse
import Nano.Parser.Par1

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace CS
open C (d1 d10 d11 d12 d13 d14 d15 d2 d3 d4 d5 d6 d7 d8 d9 k0 k1 k40 k41 k42 k43 k44)

/-- `y15`: 201,792 zero words, which the sparse form does not store -/
def y15 (h : SB) : SB := ⟨h.n + 201792, h.t⟩
theorem y5_replicate : ∀ (n : Nat) (h : Buf), C.y5 n h = h ++ List.replicate n 0
  | 0, h => by simp [C.y5]
  | n + 1, h => by rw [C.y5, y5_replicate n, bpush, List.append_assoc, List.replicate_succ]; rfl
@[par_abs] theorem y15_abs : C.y15 (abs snew) = abs (y15 snew) := by
  show C.y5 201792 [] = (List.range (0 + 201792)).map fun i => T.get .nil (i + 1)
  rw [y5_replicate, Nat.zero_add, List.nil_append]
  refine (List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩).symm
  obtain ⟨_, _, e⟩ := List.mem_map.1 hx
  exact e.symm

def y0 : Nat → SB → UInt64 → UInt64
  | 0, h, q => 0
  | n + 1, h, q =>
    if q < sget h 7 then
      if sget h (d11 + q) == 0 then q + 1 else y0 n h (q + 2)
    else 0

@[par_abs] theorem y0_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64), C.y0 n (abs a0) a1 = y0 n a0 a1
  | 0, a0, a1 => by
    simp only [C.y0, y0, par_abs]
  | n + 1, a0, a1 => by
    simp only [C.y0, y0, par_abs, y0_abs n]

def y1 (h : SB) (p : UInt64) : UInt64 :=
  if sget h (d11 + p) == 5 then p + 9 else if sget h (d11 + p) == 14 then y0 16777216 h (p + 1) else p + 1

@[par_abs] theorem y1_abs (h : SB) (p : UInt64) : C.y1 (abs h) p = y1 h p := by
  unfold C.y1 y1
  simp only [par_abs]

def y2 : Nat → SB → UInt64 → UInt64 → UInt64
  | 0, h, a, b => 0
  | n + 1, h, a, b =>
    if sget h (d11 + a) == sget h (d11 + b) then
      if sget h (d11 + a) == 0 then 1 else if sget h (d11 + (a + 1)) == sget h (d11 + (b + 1)) then y2 n h (a + 2) (b + 2) else 0
    else 0

@[par_abs] theorem y2_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.y2 n (abs a0) a1 a2 = y2 n a0 a1 a2
  | 0, a0, a1, a2 => by
    simp only [C.y2, y2, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.y2, y2, par_abs, y2_abs n]

def y7 (h : SB) (p : UInt64) : UInt64 :=
  sget h (d11 + (p + 1)) ||| ((sget h (d11 + (p + 2))) <<< 8) ||| ((sget h (d11 + (p + 3))) <<< 16) ||| ((sget h (d11 + (p + 4))) <<< 24)
  ||| ((sget h (d11 + (p + 5))) <<< 32) ||| ((sget h (d11 + (p + 6))) <<< 40) ||| ((sget h (d11 + (p + 7))) <<< 48) ||| ((sget h (d11 + (p + 8))) <<< 56)

@[par_abs] theorem y7_abs (h : SB) (p : UInt64) : C.y7 (abs h) p = y7 h p := by
  unfold C.y7 y7
  simp only [par_abs]

def y8 (t : UInt64) : UInt64 :=
  if t == 26 then 4 else if t == 27 then 5 else if t == 10 then 1 else if t == 11 then 2 else if t == 12 then 3
  else if t == 28 then 6 else if t == 29 then 7 else if t == 22 then 8 else if t == 24 then 9 else if t == 25 then 10 else 0

@[par_abs] theorem y8_abs (t : UInt64) : C.y8 t = y8 t := by
  unfold C.y8 y8
  simp only [par_abs]

def y10 (t : UInt64) : UInt64 :=
  if t == 27 then 55 else if t == 26 then 60 else if t == 10 then 65 else if t == 11 then 65 else if t == 12 then 70
  else if t == 28 then 75 else if t == 29 then 75 else if t == 22 then 58 else if t == 24 then 70 else if t == 25 then 70 else 0

@[par_abs] theorem y10_abs (t : UInt64) : C.y10 t = y10 t := by
  unfold C.y10 y10
  simp only [par_abs]

def y14 : Nat → SB → UInt64 → SB → SB
  | 0, x, i, h => h
  | n + 1, x, i, h =>
    let v := sget x i;
    if i < ssize x then y14 n x (i + 1) (spush h v) else h

@[par_abs] theorem y14_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : SB), C.y14 n (abs a0) a1 (abs a2) = abs (y14 n a0 a1 a2)
  | 0, a0, a1, a2 => by
    simp only [C.y14, y14, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.y14, y14, par_abs, y14_abs n]

def v85 : Nat → SB → UInt64 → UInt64 → SB
  | 0, h, a, b => sset h 0 0
  | n + 1, h, a, b =>
    let z := sget h 7;
    if a < z then
      if b < z then
        let x := sget h (d11+a);
        let y := sget h (d11+b);
        if x == y then
          if x == 0 then sset h 31 1 else
          if sget h (d11+a+1) == sget h (d11+b+1) then v85 n h (a+2) (b+2) else sset h 31 0
        else sset h 31 0
      else sset h 0 0
    else sset h 0 0

@[par_abs] theorem v85_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.v85 n (abs a0) a1 a2 = abs (v85 n a0 a1 a2)
  | 0, a0, a1, a2 => by
    simp only [C.v85, v85, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v85, v85, par_abs, v85_abs n]

def v86 : Nat → SB → UInt64 → SB
  | 0, h, a => sset h 0 0
  | n + 1, h, a =>
    if a < sget h 7 then
      if sget h (d11+a) == 0 then sset h 3 (a+1) else v86 n h (a+2)
    else sset h 0 0

@[par_abs] theorem v86_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64), C.v86 n (abs a0) a1 = abs (v86 n a0 a1)
  | 0, a0, a1 => by
    simp only [C.v86, v86, par_abs]
  | n + 1, a0, a1 => by
    simp only [C.v86, v86, par_abs, v86_abs n]

def v87 (h : SB) (p : UInt64) : SB :=
  let z9 := sget h (d11 + (p + 1)) ||| ((sget h (d11 + (p + 2))) <<< 8) ||| ((sget h (d11 + (p + 3))) <<< 16) ||| ((sget h (d11 + (p + 4))) <<< 24)
  ||| ((sget h (d11 + (p + 5))) <<< 32) ||| ((sget h (d11 + (p + 6))) <<< 40) ||| ((sget h (d11 + (p + 7))) <<< 48) ||| ((sget h (d11 + (p + 8))) <<< 56);
  sset h 31 z9

@[par_abs] theorem v87_abs (h : SB) (p : UInt64) : C.v87 (abs h) p = abs (v87 h p) := by
  unfold C.v87 v87
  simp only [par_abs]

def v219 (n t : UInt64) : UInt64 :=
  if n == 0 then (if t == 1 then 2 else if t == 4 then 5 else if 16383 < t then t + 1 else 0)
  else if n == 16385 then (if t == 1 then 2 else if t == 4 then 5 else 0) else 0

@[par_abs] theorem v219_abs (n : UInt64) (t : UInt64) : C.v219 n t = v219 n t := by
  unfold C.v219 v219
  simp only [par_abs]

def v91 (p : UInt64) : UInt64 := if p == 5 then 0 else if p == 8 then 3 else if p == 2 then 2 else if p == 4 then 2 else if p == 7 then 2 else if p == 9 then 2 else 1

@[par_abs] theorem v91_abs (p : UInt64) : C.v91 p = v91 p := by
  unfold C.v91 v91
  simp only [par_abs]

def v92 (p : UInt64) : UInt64 := if p == 1 then 4 else if p == 4 then 3 else if p == 5 then 2 else if p == 8 then 2 else if p == 9 then 2 else 1

@[par_abs] theorem v92_abs (p : UInt64) : C.v92 p = v92 p := by
  unfold C.v92 v92
  simp only [par_abs]

def v90 (p j : UInt64) : UInt64 := if j == 0 then if p < 5 then 3 else if p < 10 then 2 else if p == 12 then 16384 else 1 else 1

@[par_abs] theorem v90_abs (p : UInt64) (j : UInt64) : C.v90 p j = v90 p j := by
  unfold C.v90 v90
  simp only [par_abs]

def v0 (h : SB) (p : UInt64) : SB :=
  let t := sget h (d11 + p);
  let z9 := if 38 < t then if t < 48 then t - 38 else if 128 < t then if t < 132 then t - 119 else 0 else 0 else 0;
  sset h 31 z9

@[par_abs] theorem v0_abs (h : SB) (p : UInt64) : C.v0 (abs h) p = abs (v0 h p) := by
  unfold C.v0 v0
  simp only [par_abs]

def v94 (h : SB) (p : UInt64) : SB :=
  let t := sget h (d11 + p);
  let z9 := if t == 3 then 1 else if t == 36 then 2 else if t == 37 then 3 else if t == 35 then 4 else if t == 38 then 16384 else k0;
  sset h 31 z9

@[par_abs] theorem v94_abs (h : SB) (p : UInt64) : C.v94 (abs h) p = abs (v94 h p) := by
  unfold C.v94 v94
  simp only [par_abs]

def v95 (h : SB) (p : UInt64) : UInt64 := 1

@[par_abs] theorem v95_abs (h : SB) (p : UInt64) : C.v95 (abs h) p = v95 h p := by
  unfold C.v95 v95
  simp only [par_abs]

def k40 : UInt64 := 15

@[par_abs] theorem k40_abs  : C.k40  = k40  := by
  unfold C.k40 k40
  simp only [par_abs]

def k41 : UInt64 := 16

@[par_abs] theorem k41_abs  : C.k41  = k41  := by
  unfold C.k41 k41
  simp only [par_abs]

def k42 : UInt64 := 17

@[par_abs] theorem k42_abs  : C.k42  = k42  := by
  unfold C.k42 k42
  simp only [par_abs]

def k43 : UInt64 := 18

@[par_abs] theorem k43_abs  : C.k43  = k43  := by
  unfold C.k43 k43
  simp only [par_abs]

def k44 : UInt64 := 19

@[par_abs] theorem k44_abs  : C.k44  = k44  := by
  unfold C.k44 k44
  simp only [par_abs]

def v205 : Nat → SB → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, a, c, m => m
  | n + 1, h, a, c, m =>
    if c == 0 then m
    else
      let r := if sget h ((d5 + 8*a) + 0) == 2 then if sget h ((d5 + 8*a) + 2) == 0 then k1 else k0 else k0;
      v205 n h (sget h ((d5 + 8*a) + 7)) (c - 1) (m + r)

@[par_abs] theorem v205_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64) (a3 : UInt64), C.v205 n (abs a0) a1 a2 a3 = v205 n a0 a1 a2 a3
  | 0, a0, a1, a2, a3 => by
    simp only [C.v205, v205, par_abs]
  | n + 1, a0, a1, a2, a3 => by
    simp only [C.v205, v205, par_abs, v205_abs n]

def v303 (h : SB) (a : UInt64) : UInt64 := if sget h (d11 + (sget h (d7 + 8*a) - 1)) == 21 then 1 else 0

@[par_abs] theorem v303_abs (h : SB) (a : UInt64) : C.v303 (abs h) a = v303 h a := by
  unfold C.v303 v303
  simp only [par_abs]

def v210 : Nat → SB → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, h, a, s1, i, c, g => 0
  | n + 1, h, a, s1, i, c, g =>
    if i == c then 1 else
    let w := sget h (d6 + s1 + i);
    let ip := if w == 3 then (if g == 0 then k1 else k0) else k0;
    let ia := if sget h ((d5 + 8*a) + 0) == 2 then if sget h ((d5 + 8*a) + 2) == 0 then k1 else k0 else k0;
    let g2 := if w == 3 then k1 else g;
    if ip == ia then v210 n h (sget h ((d5 + 8*a) + 7)) s1 (i + 1) c g2 else 0

@[par_abs] theorem v210_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64) (a3 : UInt64) (a4 : UInt64) (a5 : UInt64), C.v210 n (abs a0) a1 a2 a3 a4 a5 = v210 n a0 a1 a2 a3 a4 a5
  | 0, a0, a1, a2, a3, a4, a5 => by
    simp only [C.v210, v210, par_abs]
  | n + 1, a0, a1, a2, a3, a4, a5 => by
    simp only [C.v210, v210, par_abs, v210_abs n]

def v209 : Nat → SB → UInt64 → UInt64
  | 0, h, u => 0
  | n + 1, h, u =>
    if u < sget h 9 then
      let t := sget h ((d5 + 8*u) + 0);
      let a := sget h ((d5 + 8*u) + 1);
      let w := sget h ((d5 + 8*u) + 3);
      let c := sget h ((d5 + 8*u) + 6);
      let f := sget h ((d5 + 8*u) + 5);
      let m := v205 16777216 h f c 0;
      let p0 := if c == 0 then k0 else if sget h ((d5 + 8*f) + 0) == 2 then if sget h ((d5 + 8*f) + 2) == 0 then k1 else k0 else k0;
      let r := if m == 0 then (if t == 9 then (if a < 4 then k0 else k1) else k1)
               else if t == 8 then k1
               else if t == 6 then (if w == 0 then k1 else k0)
               else if t == 9 then (if a < 4 then (if m == 1 then p0 else k0) else k0)
               else k0;
      let d := (sget h 12) - 1;
      let r2 := if t == 8 then (if sget h (d7 + 8*a + 6) == c then v210 16777216 h f (sget h (d7 + 8*a + 5)) 0 c (v303 h a) else k0)
                else if t == 6 then (if w == 0 then (if sget h 12 == 0 then k0 else if sget h (d7 + 8*d + 6) == c + 1 then v210 16777216 h f (sget h (d7 + 8*d + 5) + 1) 0 c (v303 h d) else k0) else k1)
                else if t == 11 then
                  (if c == 0 then (if sget h 12 == 0 then k0 else if sget h (d7 + 8*d + 6) == c + 1 then v210 16777216 h f (sget h (d7 + 8*d + 5) + 1) 0 c (v303 h d) else k0)
                   else if sget h ((d5 + 8*f) + 0) == 6 then (if sget h ((d5 + 8*f) + 3) == 0 then k1 else (if sget h 12 == 0 then k0 else if sget h (d7 + 8*d + 6) == c + 1 then v210 16777216 h f (sget h (d7 + 8*d + 5) + 1) 0 c (v303 h d) else k0))
                   else (if sget h 12 == 0 then k0 else if sget h (d7 + 8*d + 6) == c + 1 then v210 16777216 h f (sget h (d7 + 8*d + 5) + 1) 0 c (v303 h d) else k0))
                else k1;
      if r == 1 then (if r2 == 1 then v209 n h (u + 1) else 0) else 0
    else 1

@[par_abs] theorem v209_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64), C.v209 n (abs a0) a1 = v209 n a0 a1
  | 0, a0, a1 => by
    simp only [C.v209, v209, par_abs]
  | n + 1, a0, a1 => by
    simp only [C.v209, v209, par_abs, v209_abs n]

def v1 (h : SB) (c a b : UInt64) : SB :=
  if (sget h 5) < d12 then
    let j := d1 + 3 * (sget h 5);
    let h := sset h (j) (c);
    let h := sset h (j + 1) (a);
    let h := sset h (j + 2) (b);
    let z40 := ((sget h 5) + 1);
    let h := sset h (5) z40;
    h
  else
    sset h 0 0

@[par_abs] theorem v1_abs (h : SB) (c : UInt64) (a : UInt64) (b : UInt64) : C.v1 (abs h) c a b = abs (v1 h c a b) := by
  unfold C.v1 v1
  simp only [par_abs]

def v2 : Nat → SB → UInt64 → UInt64 → UInt64 → SB
  | 0, h, j, z, c => sset h 0 0
  | n + 1, h, j, z, c =>
    if c == 0 then h else
    let x := sget h (d3 + j);
    let y := sget h (d3 + j + 1);
    let h := sset h (d5 + 8*x + 7) y;
    v2 n h (j + 1) z (c - 1)

@[par_abs] theorem v2_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64) (a3 : UInt64), C.v2 n (abs a0) a1 a2 a3 = abs (v2 n a0 a1 a2 a3)
  | 0, a0, a1, a2, a3 => by
    simp only [C.v2, v2, par_abs]
  | n + 1, a0, a1, a2, a3 => by
    simp only [C.v2, v2, par_abs, v2_abs n]

def v5 (h : SB) (c a b w t n : UInt64) : SB :=
  if (sget h 9) < d13 then
    if n < (sget h 8) + 1 then
      let j := (sget h 8) - n;
      if j < d4 then
        let x := sget h (d3 + j);
        let z := (sget h 9);
        let q := d5 + 8*z;
        let h := sset h (q) (c);
        let h := sset h (q + 1) (a);
        let h := sset h (q + 2) (b);
        let h := sset h (q + 3) (w);
        let h := sset h (q + 4) (t);
        let h := sset h (q + 5) (x);
        let h := sset h (q + 6) (n);
        let h := if n == 0 then h else v2 16777216 h j z (n - 1);
        let h := sset h (d3 + j) (z);
        let h := sset h (8) (j + 1);
        let h := sset h (9) (z + 1);
        h
      else
        sset h 0 0
    else
      sset h 0 0
  else
    sset h 0 0

@[par_abs] theorem v5_abs (h : SB) (c : UInt64) (a : UInt64) (b : UInt64) (w : UInt64) (t : UInt64) (n : UInt64) : C.v5 (abs h) c a b w t n = abs (v5 h c a b w t n) := by
  unfold C.v5 v5
  simp only [par_abs]

def v6 (h : SB) (x s w : UInt64) : SB :=
  if (sget h 4) < d14 then
    let j := d9 + 4 * (sget h 4);
    let h := sset h (j) (x);
    let h := sset h (j + 1) (s);
    let h := sset h (j + 2) (w);
    let h := sset h (j + 3) 0;
    let z40 := ((sget h 4) + 1);
    let h := sset h (4) z40;
    h
  else
    sset h 0 0

@[par_abs] theorem v6_abs (h : SB) (x : UInt64) (s : UInt64) (w : UInt64) : C.v6 (abs h) x s w = abs (v6 h x s w) := by
  unfold C.v6 v6
  simp only [par_abs]

def v7 : Nat → SB → UInt64 → UInt64 → SB
  | 0, h, j, x => sset h 0 0
  | n + 1, h, j, x =>
    if j == 0 then sset h 21 0 else
    let s := sget h (d9 + 4*(j - 1));
    let h2 := v85 16777216 h (s + 1) (x + 1);
    let f := sget h2 31;
    if f == 1 then sset h2 21 j else v7 n h2 (j - 1) x

@[par_abs] theorem v7_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.v7 n (abs a0) a1 a2 = abs (v7 n a0 a1 a2)
  | 0, a0, a1, a2 => by
    simp only [C.v7, v7, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v7, v7, par_abs, v7_abs n]

def v84 : Nat → SB → UInt64 → UInt64 → UInt64
  | 0, h, a, s => s
  | n + 1, h, a, s =>
    if sget h (d11 + a) == 1 then v84 n h (a + 2) (s * 33 + sget h (d11 + a + 1)) else s

@[par_abs] theorem v84_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.v84 n (abs a0) a1 a2 = v84 n a0 a1 a2
  | 0, a0, a1, a2 => by
    simp only [C.v84, v84, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v84, v84, par_abs, v84_abs n]

def v83 : Nat → SB → UInt64 → UInt64 → UInt64 → SB
  | 0, h, j, x, c => sset h 0 0
  | n + 1, h, j, x, c =>
    if c == 0 then sset h 22 0 else
    let r := d7 + 8 * (c - 1);
    if j < c then v83 n h j x (sget h (r + 7)) else
    let h2 := v85 16777216 h (sget h r + 1) (x + 1);
    if sget h2 31 == 1 then sset h2 22 c else v83 n h2 j x (sget h2 (r + 7))

@[par_abs] theorem v83_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64) (a3 : UInt64), C.v83 n (abs a0) a1 a2 a3 = abs (v83 n a0 a1 a2 a3)
  | 0, a0, a1, a2, a3 => by
    simp only [C.v83, v83, par_abs]
  | n + 1, a0, a1, a2, a3 => by
    simp only [C.v83, v83, par_abs, v83_abs n]

def v8 (h : SB) (j x : UInt64) : SB :=
  v83 16777216 h j x (sget h (d9 + d10 + (v84 16777216 h (x + 1) 0 &&& 1023)))

@[par_abs] theorem v8_abs (h : SB) (j : UInt64) (x : UInt64) : C.v8 (abs h) j x = abs (v8 h j x) := by
  unfold C.v8 v8
  simp only [par_abs]

def v9 (h : SB) (s : UInt64) : SB :=
  let z9 := if s < 5 then 1 else if 16383 < s then 1 else sget h ((d6 + d8) + 3*(s - 5) + 2);
  sset h 31 z9

@[par_abs] theorem v9_abs (h : SB) (s : UInt64) : C.v9 (abs h) s = abs (v9 h s) := by
  unfold C.v9 v9
  simp only [par_abs]

def v10 : Nat → SB → UInt64 → UInt64 → UInt64 → SB
  | 0, h, x, y, j => sset h 0 0
  | n + 1, h, x, y, j =>
    let b := d6 + d8 + 3*j;
    if j == sget h 26 then
      if j < d15 then
        let h := v9 h x;
        let z21 := sget h 31;
        let h := v9 h y;
        let z22 := sget h 31;
        let w := z21 + z22;
        if 1048575 < w then sset h 0 0 else
        sset (sset (sset (sset (sset h b x) (b + 1) y) (b + 2) w) 26 (j + 1)) 25 (j + 5)
      else sset h 0 0
    else if sget h b == x then
      let r1 := sget h (b + 1);
      if r1 == y then (if 1048575 < sget h (b + 2) then sset h 0 0 else sset h 25 (j + 5)) else v10 n h x y (j + 1)
    else v10 n h x y (j + 1)

@[par_abs] theorem v10_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64) (a3 : UInt64), C.v10 n (abs a0) a1 a2 a3 = abs (v10 n a0 a1 a2 a3)
  | 0, a0, a1, a2, a3 => by
    simp only [C.v10, v10, par_abs]
  | n + 1, a0, a1, a2, a3 => by
    simp only [C.v10, v10, par_abs, v10_abs n]

def v14 (h : SB) (x j : UInt64) : SB :=
  let z9 := if x < d2 then sget h (d6 + (sget h (d7 + 8 * (x) + 5)) + j) else v90 (x - d2) j;
  sset h 31 z9

@[par_abs] theorem v14_abs (h : SB) (x : UInt64) (j : UInt64) : C.v14 (abs h) x j = abs (v14 h x j) := by
  unfold C.v14 v14
  simp only [par_abs]

def v15 (h : SB) (a : UInt64) : SB :=
  let z9 := if a < d2 then (sget h (d7 + 8 * (a) + 6)) else v91 (a - d2);
  sset h 31 z9

@[par_abs] theorem v15_abs (h : SB) (a : UInt64) : C.v15 (abs h) a = abs (v15 h a) := by
  unfold C.v15 v15
  simp only [par_abs]

def v93 (h : SB) (x b : UInt64) : SB :=
  let h := v0 h x;
  let z21 := sget h 31;
  let j := z21;
  if j == 0 then
    sset h 0 0
  else
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let z40 := ((sget h 8));
    let h := v1 h 45 (d2 + j) z40;
    let h := v1 h 44 (d2 + j) (v91 j);
    h

@[par_abs] theorem v93_abs (h : SB) (x : UInt64) (b : UInt64) : C.v93 (abs h) x b = abs (v93 h x b) := by
  unfold C.v93 v93
  simp only [par_abs]

def v100 (h : SB) (a b : UInt64) : SB :=
  let h := v1 h 2 (a) (0);
  let h := v1 h 3 (0) (b);
  h

@[par_abs] theorem v100_abs (h : SB) (a : UInt64) (b : UInt64) : C.v100 (abs h) a b = abs (v100 h a b) := by
  unfold C.v100 v100
  simp only [par_abs]

def v216 (a b : UInt64) : UInt64 :=
  if a == b then a + 1 else
  let r := v219 a b;
  if 0 < r then r else v219 b a

@[par_abs] theorem v216_abs (a : UInt64) (b : UInt64) : C.v216 a b = v216 a b := by
  unfold C.v216 v216
  simp only [par_abs]

def v101 (h : SB) (a b : UInt64) : SB :=
  let t := sget h (d11 + (sget h 3) + 0);
  let o := y8 t;
  let r := y10 t;
  if o == 0 then
    h
  else
    if r < a then
      h
    else
      if (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 4)) == 0 then
        let z40 := ((sget h 3) + 1);
        let h := sset h (3) z40;
        let h := v1 h 2 (a) (0);
        let h := v1 h 5 (o) (0);
        let h := v1 h 1 (r + 1) (2);
        h
      else
        sset h 0 0

@[par_abs] theorem v101_abs (h : SB) (a : UInt64) (b : UInt64) : C.v101 (abs h) a b = abs (v101 h a b) := by
  unfold C.v101 v101
  simp only [par_abs]

def v400 (h : SB) (a : UInt64) : SB :=
  if a - 1 < 3 then v5 h 9 (a + 10) 0 4 0 2
  else if a < 9 then sset h 0 0
  else
    let h := v5 h 3 a 0 1 0 2;
    v5 h 6 1 0 4 0 1

@[par_abs] theorem v400_abs (h : SB) (a : UInt64) : C.v400 (abs h) a = abs (v400 h a) := by
  unfold C.v400 v400
  simp only [par_abs]

def v221 (h : SB) (k : UInt64) : SB := v5 (v5 h 1 k 0 0 0 0) 3 4 0 16384 0 2

@[par_abs] theorem v221_abs (h : SB) (k : UInt64) : C.v221 (abs h) k = abs (v221 h k) := by
  unfold C.v221 v221
  simp only [par_abs]

def v222 (h : SB) (a : UInt64) : SB :=
  let h := if a - 6 < 2 then v221 h 7 else h;
  let h := v5 h 3 a 0 16384 0 2;
  if (if a - 1 < 3 then 1 else if a == 6 then 1 else k0) == 1 then v221 h 255 else h

@[par_abs] theorem v222_abs (h : SB) (a : UInt64) : C.v222 (abs h) a = abs (v222 h a) := by
  unfold C.v222 v222
  simp only [par_abs]

def v103 (h : SB) (a b : UInt64) : SB :=
  let x := sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 2))) + 3);
  let y := sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3);
  let w := v216 x y;
  if w == 0 then sset h 0 0 else
  if w == 2 then v5 h 3 a 0 1 0 2 else
  if w == 16385 then v222 h a else
  if w == 5 then v400 h a else
  if (if w == 1 then 1 else if 16385 < w then 1 else k0) == 1 then v5 h 3 a 0 1 0 2 else sset h 0 0

@[par_abs] theorem v103_abs (h : SB) (a : UInt64) (b : UInt64) : C.v103 (abs h) a b = abs (v103 h a b) := by
  unfold C.v103 v103
  simp only [par_abs]

def v104b (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 32 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 6 (0) (b);
    let h := v1 h 1 (0) (2);
    h
  else
    if (sget h (d11 + (sget h 3) + 0)) == 2 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      let h := v1 h 41 (0) (b);
      h
    else
      if (sget h (d11 + (sget h 3) + 0)) == 5 then
        let z40 := (sget h 3);
        let h := v87 h z40;
        let z21 := sget h 31;
        let v := z21;
        let z40 := ((sget h 3) + 9);
        let h := sset h (3) z40;
        v5 h (1) (v) (0) (if v < 256 then 0 else 16385) (0) (0)
      else
        if (sget h (d11 + (sget h 3) + 0)) == 6 then
          let z40 := ((sget h 3) + 1);
          let h := sset h (3) z40;
          let h := v1 h 40 (0) (0);
          let h := v1 h 1 (0) (b);
          h
        else
          if (sget h (d11 + (sget h 3) + 0)) == 14 then
            let x := (sget h 3);
            let z40 := (sget h 3);
            let h := v0 h z40;
            let z21 := sget h 31;
            let u := (z21);
            let z40 := (sget h 4);
            let h := v7 16777216 h z40 x;
            let z40 := ((sget h 12) + 1);
            let h := v8 h z40 x;
            let z40 := ((sget h 3) + 1);
            let h := v86 16777216 h z40;
            if (sget h 21) == 0 then
              if (sget h 22) == 0 then
                if u == 0 then
                  sset h 0 0
                else
                  let z40 := ((sget h 8));
                  let h := v1 h 45 (d2 + u) z40;
                  let h := v1 h 44 (d2 + u) (v91 u);
                  h
              else
                let j := (sget h 22) - 1;
                if j == (sget h 12) then
                  if (sget h 30) == 1 then
                    if b == 1 then
                      let h := v1 h 46 (0) (0);
                      h
                    else
                      let h := v1 h 46 (1) (0);
                      h
                  else
                    sset h 0 0
                else
                  let z40 := ((sget h 8));
                  let h := v1 h 45 (j) z40;
                  let z40 := ((sget h (d7 + 8 * (j) + 6)));
                  let h := v1 h 44 (j) z40;
                  h
            else
              let j := d9 + 4*((sget h 21) - 1);
              let s := sget h (j + 1);
              let w := sget h (j + 2);
              let w := if w == 0 then 4 else w;
              let h := v9 h (w);
              let z21 := sget h 31;
              let z22 := if sget h (j + 3) == 1 then k0 else z21;
              v5 h (2) (s) (z22) (w) (0) (0)
          else
            let z40 := (sget h 3);
            if (sget h (d11 + z40)) == 30 then
              if (sget h (d11 + z40 + 1)) == 31 then
                let h := sset h 3 (z40 + 2);
                v5 h 9 5 0 3 0 0
              else sset h 0 0
            else v93 h z40 b

@[par_abs] theorem v104b_abs (h : SB) (a : UInt64) (b : UInt64) : C.v104b (abs h) a b = abs (v104b h a b) := by
  unfold C.v104b v104b
  simp only [par_abs]

def v104 (h : SB) (a b : UInt64) : SB :=
  let t := sget h (d11 + (sget h 3) + 0);
  if b == 2 then
    if t == 32 then sset h 0 0 else if t == 2 then sset h 0 0 else v104b h a 0
  else v104b h a b

@[par_abs] theorem v104_abs (h : SB) (a : UInt64) (b : UInt64) : C.v104 (abs h) a b = abs (v104 h a b) := by
  unfold C.v104 v104
  simp only [par_abs]

def v105 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 7 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    h
  else
    if (sget h (d11 + (sget h 3) + 0)) == k40 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      let h := v1 h 42 (0) (0);
      let h := v1 h 90 (0) (0);
      let h := v1 h 1 (0) (0);
      h
    else
      sset h 0 0

@[par_abs] theorem v105_abs (h : SB) (a : UInt64) (b : UInt64) : C.v105 (abs h) a b = abs (v105 h a b) := by
  unfold C.v105 v105
  simp only [par_abs]

def v106 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 7 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    h
  else
    sset h 0 0

@[par_abs] theorem v106_abs (h : SB) (a : UInt64) (b : UInt64) : C.v106 (abs h) a b = abs (v106 h a b) := by
  unfold C.v106 v106
  simp only [par_abs]

def v107 (h : SB) (a b : UInt64) : SB :=
  if (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 2))) + 4)) == 0 then
    if (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 4)) == 0 then
      let z40 := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 2))) + 3));
      let z41 := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3));
      let z40 := if z40 == 0 then 1 else if z40 == 16385 then 1 else z40;
      let z41 := if z41 == 0 then 1 else if z41 == 16385 then 1 else z41;
      let h := v10 16777216 h z40 z41 0;
      let z40 := ((sget h 25));
      v5 h (6) (2) (0) z40 (0) (2)
    else
      sset h 0 0
  else
    sset h 0 0

@[par_abs] theorem v107_abs (h : SB) (a : UInt64) (b : UInt64) : C.v107 (abs h) a b = abs (v107 h a b) := by
  unfold C.v107 v107
  simp only [par_abs]

def v108 (h : SB) (a b : UInt64) : SB :=
  let t := sget h (d11 + (sget h 3) + 0);
  let c := if t == 23 then k1 else if t == 20 then 2 else if t == 60 then 4 else k0;
  if c == 0 then
    sset h 0 0
  else
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 7 (c) (b);
    let h := v1 h 1 (0) (2);
    h

@[par_abs] theorem v108_abs (h : SB) (a : UInt64) (b : UInt64) : C.v108 (abs h) a b = abs (v108 h a b) := by
  unfold C.v108 v108
  simp only [par_abs]

def v109 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 33 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 9 (a) (0);
    let h := v1 h 1 (0) (b);
    let h := v1 h 8 (0) (0);
    let h := v1 h 1 (0) (b);
    h
  else
    sset h 0 0

@[par_abs] theorem v109_abs (h : SB) (a : UInt64) (b : UInt64) : C.v109 (abs h) a b = abs (v109 h a b) := by
  unfold C.v109 v109
  simp only [par_abs]

def v110 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 34 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    h
  else
    sset h 0 0

@[par_abs] theorem v110_abs (h : SB) (a : UInt64) (b : UInt64) : C.v110 (abs h) a b = abs (v110 h a b) := by
  unfold C.v110 v110
  simp only [par_abs]

def v111 (h : SB) (a b : UInt64) : SB :=
  let c := v216 (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 4))) + 3)) (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 3))) + 3));
  let c := if c == 1 then k1 else if c == 2 then k1 else if c == 5 then k1 else if 16384 < c then k1 else k0;
  if c == 1 then
    let w := v216 (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 2))) + 3)) (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3));
    if w == 0 then sset h 0 0 else
    let t := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 2))) + 4)) ||| (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 4));
    v5 h (4) (a) (0) (w - 1) (t) (4)
  else
    sset h 0 0

@[par_abs] theorem v111_abs (h : SB) (a : UInt64) (b : UInt64) : C.v111 (abs h) a b = abs (v111 h a b) := by
  unfold C.v111 v111
  simp only [par_abs]

def v112 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 14 then
    let x := (sget h 3);
    let z40 := ((sget h 3) + 1);
    let h := v86 16777216 h z40;
    if (sget h (d11 + (sget h 3) + 0)) == 9 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      let h := v1 h 11 (x) (b);
      let h := v1 h 1 (0) (0);
      h
    else
      sset h 0 0
  else
    if (sget h (d11 + (sget h 3) + 0)) == 6 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      let h := v1 h 50 (0) (b);
      h
    else
      sset h 0 0

@[par_abs] theorem v112_abs (h : SB) (a : UInt64) (b : UInt64) : C.v112 (abs h) a b = abs (v112 h a b) := by
  unfold C.v112 v112
  simp only [par_abs]

def v113 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 14 then
    let x := (sget h 3);
    let z40 := ((sget h 3) + 1);
    let h := v86 16777216 h z40;
    if (sget h (d11 + (sget h 3) + 0)) == k40 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      let h := v1 h 51 (x) (b);
      h
    else
      sset h 0 0
  else
    sset h 0 0

@[par_abs] theorem v113_abs (h : SB) (a : UInt64) (b : UInt64) : C.v113 (abs h) a b = abs (v113 h a b) := by
  unfold C.v113 v113
  simp only [par_abs]

def v114 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 14 then
    let y := (sget h 3);
    let z40 := ((sget h 3) + 1);
    let h := v86 16777216 h z40;
    if (sget h (d11 + (sget h 3) + 0)) == 7 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      if (sget h (d11 + (sget h 3) + 0)) == 9 then
        let z40 := ((sget h 3) + 1);
        let h := sset h (3) z40;
        let h := v1 h 53 (y) (b);
        let h := v1 h 52 (a) (b);
        let h := v1 h 1 (0) (0);
        h
      else
        sset h 0 0
    else
      sset h 0 0
  else
    sset h 0 0

@[par_abs] theorem v114_abs (h : SB) (a : UInt64) (b : UInt64) : C.v114 (abs h) a b = abs (v114 h a b) := by
  unfold C.v114 v114
  simp only [par_abs]

def v115 (h : SB) (a b : UInt64) : SB :=
  let h := sset h (29) (a);
  h

@[par_abs] theorem v115_abs (h : SB) (a : UInt64) (b : UInt64) : C.v115 (abs h) a b = abs (v115 h a b) := by
  unfold C.v115 v115
  simp only [par_abs]

def v116 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 13 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let s := (sget h 11);
    let w := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3));
    let w := if w == 0 then 4 else if w == 16385 then 4 else w;
    let j := (sget h 4);
    let h := v1 h 12 (s) (j);
    let h := v1 h 1 (0) (b);
    let h := v9 h (w);
    let z21 := sget h 31;
    if 1048575 < s + z21 then sset h 0 0 else
    let h := sset h (11) (s + (z21));
    v6 h a s w
  else
    sset h 0 0

@[par_abs] theorem v116_abs (h : SB) (a : UInt64) (b : UInt64) : C.v116 (abs h) a b = abs (v116 h a b) := by
  unfold C.v116 v116
  simp only [par_abs]

def v117 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 13 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let s := (sget h 11);
    let w := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3));
    let j := (sget h 4);
    let h := v1 h 12 (s) (j);
    let h := v1 h 1 (0) (b);
    let h := v9 h (w);
    let z21 := sget h 31;
    if 1048575 < s + z21 then sset h 0 0 else
    let h := sset h (11) (s + (z21));
    if (if 4 < w then (if w < 16384 then 1 else 0) else k0) == 1 then
      let x := (sget h 29);
      let l := (sget h ((d6 + d8) + 3*(w - 5)));
      let r := (sget h ((d6 + d8) + 3*(w - 5) + 1));
      let h := v9 h (l);
      let z21 := sget h 31;
      let z := s + (z21);
      let h := v6 h x s l;
      v6 h a z r
    else
      sset h 0 0
  else
    sset h 0 0

@[par_abs] theorem v117_abs (h : SB) (a : UInt64) (b : UInt64) : C.v117 (abs h) a b = abs (v117 h a b) := by
  unfold C.v117 v117
  simp only [par_abs]

def v118 (h : SB) (a b : UInt64) : SB :=
  let w := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3));
  let t := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 4));
  let z40 := ((sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 2))) + 3)));
  let h := v9 h z40;
  let z21 := sget h 31;
  let z := (z21);
  let h := sset h (4) (b);
  v5 h (5) (a) (z) (w) (t) (2)

@[par_abs] theorem v118_abs (h : SB) (a : UInt64) (b : UInt64) : C.v118 (abs h) a b = abs (v118 h a b) := by
  unfold C.v118 v118
  simp only [par_abs]

def v119 (h : SB) (a b : UInt64) : SB :=
  if b == 0 then
    h
  else
    let h := v1 h 44 (a) (b - 1);
    let h := v1 h 43 (0) (0);
    h

@[par_abs] theorem v119_abs (h : SB) (a : UInt64) (b : UInt64) : C.v119 (abs h) a b = abs (v119 h a b) := by
  unfold C.v119 v119
  simp only [par_abs]

def v120 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 6 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 40 (0) (0);
    let h := v1 h 1 (0) (0);
    h
  else
    if (sget h (d11 + (sget h 3) + 0)) == 5 then
      let h := v1 h 3 (0) (0);
      h
    else
      if (sget h (d11 + (sget h 3) + 0)) == 14 then
        let z40 := (sget h 4);
        let z41 := (sget h 3);
        let h := v7 16777216 h z40 z41;
        if (sget h 21) == 0 then
          let h := v1 h 55 (0) (0);
          h
        else
          let z40 := ((sget h 3) + 1);
          let h := v86 16777216 h z40;
          let j := d9 + 4*((sget h 21) - 1);
          let s := sget h (j + 1);
          let w := sget h (j + 2);
          let w := if w == 0 then 4 else w;
          let h := v9 h (w);
          let z21 := sget h 31;
          let z22 := if sget h (j + 3) == 1 then k0 else z21;
          v5 h (2) (s) (z22) (w) (0) (0)
      else
        let h := v1 h 55 (0) (0);
        h

@[par_abs] theorem v120_abs (h : SB) (a : UInt64) (b : UInt64) : C.v120 (abs h) a b = abs (v120 h a b) := by
  unfold C.v120 v120
  simp only [par_abs]

def v206 : Nat → SB → UInt64 → UInt64 → SB
  | 0, h, p, j => sset h 0 0
  | n + 1, h, p, j =>
    if j == 0 then h else
    let x := sget h (p + j);
    let y := sget h (p + j - 1);
    let h := sset h (p + j) y;
    let h := sset h (p + j - 1) x;
    v206 n h p (j - 1)

@[par_abs] theorem v206_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.v206 n (abs a0) a1 a2 = abs (v206 n a0 a1 a2)
  | 0, a0, a1, a2 => by
    simp only [C.v206, v206, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v206, v206, par_abs, v206_abs n]

def v302 (h : SB) (q : UInt64) : UInt64 :=
  let a := d5 + 8 * sget h (q + 5);
  let b := d5 + 8 * sget h (a + 5);
  if sget h (q + 6) == 1 then (if sget h a == 6 then (if sget h (a + 6) == 1 then (if sget h b == 9 then (if sget h (b + 1) == 6 then (if sget h (b + 6) == 1 then (if sget h (d5 + 8 * sget h (b + 5)) == 2 then 1 else 0) else 0) else 0) else 0) else 0) else 0) else 0

@[par_abs] theorem v302_abs (h : SB) (q : UInt64) : C.v302 (abs h) q = v302 h q := by
  unfold C.v302 v302
  simp only [par_abs]

def v215 (h : SB) (q : UInt64) : UInt64 :=
  if sget h q == 1 then 1 else if sget h q == 2 then 1 else if sget h q == 9 then (if sget h (q + 1) == 1 then 1 else 0) else if sget h q == 6 then v302 h q else 0

@[par_abs] theorem v215_abs (h : SB) (q : UInt64) : C.v215 (abs h) q = v215 h q := by
  unfold C.v215 v215
  simp only [par_abs]

def v121 (h : SB) (a b : UInt64) : SB :=
  let n := (sget h 8) - b;
  let k := if a < d2 then sget h (d7+8*a+4) else 0;
  let h := if k < 2 then h else if v215 h (d5 + 8 * (sget h (d3 + b + k - 1))) == 1 then v206 16777216 h (d3 + b) (k - 1) else sset h 0 0;
  let h := v1 h 48 (a) (n);
  let h := v1 h 47 (a) (n);
  h

@[par_abs] theorem v121_abs (h : SB) (a : UInt64) (b : UInt64) : C.v121 (abs h) a b = abs (v121 h a b) := by
  unfold C.v121 v121
  simp only [par_abs]

def v122 (h : SB) (a b : UInt64) : SB :=
  if b == 0 then
    h
  else
    let j := (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - b))) + 3));
    let h := v15 h a;
    let z21 := sget h 31;
    let z := (z21) - b;
    let h := v14 h (a) (z);
    let z21 := sget h 31;
    let w := (z21);
    if v216 j w == w + 1 then
      let h := v1 h 47 (a) (b - 1);
      h
    else
      sset h 0 0

@[par_abs] theorem v122_abs (h : SB) (a : UInt64) (b : UInt64) : C.v122 (abs h) a b = abs (v122 h a b) := by
  unfold C.v122 v122
  simp only [par_abs]

def v300 (h : SB) (p b : UInt64) : UInt64 :=
  if p - 1 < 3 then
    let q := d5 + 8 * (sget h (d3 + (sget h 8) - b));
    if sget h q == 2 then (if sget h (q + 2) == 0 then 0 else 1) else 1
  else 0

@[par_abs] theorem v300_abs (h : SB) (p : UInt64) (b : UInt64) : C.v300 (abs h) p b = v300 h p b := by
  unfold C.v300 v300
  simp only [par_abs]

def v301 (h : SB) (p b : UInt64) : SB :=
  if p == 2 then
    let h := v5 h 9 7 0 1 0 b;
    let h := v5 h 1 255 0 0 0 0;
    let h := v5 h 6 1 0 1 0 1;
    v5 h 3 4 0 1 0 2
  else
    let h := v5 h 9 6 0 1 0 b;
    let h := v5 h 6 1 0 1 0 1;
    if p == 1 then v5 h 6 1 0 4 0 1 else h

@[par_abs] theorem v301_abs (h : SB) (p : UInt64) (b : UInt64) : C.v301 (abs h) p b = abs (v301 h p b) := by
  unfold C.v301 v301
  simp only [par_abs]

def v223 (h : SB) (p b : UInt64) : SB :=
  if (if b == 1 then sget h (d5 + 8 * sget h (d3 + (sget h 8) - 1) + 3) else 0) == (if p == 12 then 16384 else 1) then
    let h := if p == 11 then v221 h 255 else v5 (v5 h 6 1 0 1 0 1) 6 1 0 1 0 1;
    v5 h 6 1 0 (if p == 12 then 1 else 16384) 0 1
  else sset h 0 0

@[par_abs] theorem v223_abs (h : SB) (p : UInt64) (b : UInt64) : C.v223 (abs h) p b = abs (v223 h p b) := by
  unfold C.v223 v223
  simp only [par_abs]

def v123 (h : SB) (a b : UInt64) : SB :=
  if a < d2 then
    let z40 := ((sget h (d7 + 8 * (a) + 3)));
    v5 h (8) (a) (b) z40 (0) (b)
  else if v300 h (a - d2) b == 1 then v301 h (a - d2) b
  else if d2 + 9 < a then v223 h (a - d2) b
  else
    v5 h (9) (a - d2) (0) (v92 (a - d2)) (0) (b)

@[par_abs] theorem v123_abs (h : SB) (a : UInt64) (b : UInt64) : C.v123 (abs h) a b = abs (v123 h a b) := by
  unfold C.v123 v123
  simp only [par_abs]

def v207 (h : SB) (a b : UInt64) : SB :=
  let p := sget h 3;
  if sget h (d11 + p) == 14 then
    let h := v7 16777216 h (sget h 4) p;
    if sget h 21 == 0 then sset h 0 0 else
    if sget h (d9 + 4*((sget h 21) - 1) + 2) == 0 then v86 16777216 h (p + 1) else sset h 0 0
  else sset h 0 0

@[par_abs] theorem v207_abs (h : SB) (a : UInt64) (b : UInt64) : C.v207 (abs h) a b = abs (v207 h a b) := by
  unfold C.v207 v207
  simp only [par_abs]

def v124 (h : SB) (a b : UInt64) : SB :=
  let f := sget h 12;
  let j := sget h (d7+8*f+6) - 1;
  let k := sget h (d7+8*f+4) - 1;
  let h := if a == 0 then v1 h 54 f j else v1 (v5 h 2 0 1 4 0 0) 48 f (j + 1);
  let h := v1 h 47 f j;
  let h := v1 h 44 f (j - k);
  let h := v1 h 56 0 0;
  v1 h 44 f k

@[par_abs] theorem v124_abs (h : SB) (a : UInt64) (b : UInt64) : C.v124 (abs h) a b = abs (v124 h a b) := by
  unfold C.v124 v124
  simp only [par_abs]

def v208 : Nat → SB → UInt64 → UInt64
  | 0, h, p => 0
  | n + 1, h, p =>
    if p < sget h 7 then
      let t := sget h (d11 + p);
      if t == 7 then v208 n h (p + 1) else if y8 t == 0 then (if t == k40 then 1 else 0) else 1
    else 0

@[par_abs] theorem v208_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64), C.v208 n (abs a0) a1 = v208 n a0 a1
  | 0, a0, a1 => by
    simp only [C.v208, v208, par_abs]
  | n + 1, a0, a1 => by
    simp only [C.v208, v208, par_abs, v208_abs n]

def v125 (h : SB) (a b : UInt64) : SB :=
  let w := sget h (d7+8*a+3);
  if v208 16777216 h (sget h 3) == 1 then
    if b == 0 then sset h 0 0 else
    let x := sget h (d3 + (sget h 8) - b);
    let h := v5 h 2 0 1 4 0 0;
    let h := v5 h 8 a (b + 1) w 0 (b + 1);
    if v205 16777216 h x b 0 == b then sset h 0 0 else
    let z := (sget h 9) - 1;
    let l := z - 1;
    let h := sset h (d5 + 8*z + 5) l;
    sset h (d5 + 8*l + 7) x
  else
  let h := if b == 1 then h else v5 h 6 b 0 0 0 b;
  v5 h 11 0 0 w 1 1

@[par_abs] theorem v125_abs (h : SB) (a : UInt64) (b : UInt64) : C.v125 (abs h) a b = abs (v125 h a b) := by
  unfold C.v125 v125
  simp only [par_abs]

def v126 (h : SB) (a b : UInt64) : SB :=
  let p := sget h 3;
  let t := sget h (d11+p);
  if t == 14 then
    let f := sget h 12;
    let h := v8 h f p;
    let j := sget h 22;
    if j == 0 then sset h 0 0 else
    if sget h (d7+8*(j-1)+6) == 0 then
      let w := sget h (d7+8*(j-1)+3);
      let h := v86 16777216 h (p+1);
      v5 h 8 (j-1) 0 w 0 0
    else sset h 0 0
  else if t == 30 then
    if sget h (d11 + p + 1) == 31 then
      let h := sset h 3 (p + 2);
      v5 h 9 5 0 3 0 0
    else sset h 0 0
  else
    let h := v0 h p;
    if sget h 31 == 5 then
      let h := sset h 3 (p+1);
      v5 h 9 5 0 2 0 0
    else sset h 0 0

@[par_abs] theorem v126_abs (h : SB) (a : UInt64) (b : UInt64) : C.v126 (abs h) a b = abs (v126 h a b) := by
  unfold C.v126 v126
  simp only [par_abs]

def v127 (h : SB) (a b : UInt64) : SB :=
  if v209 16777216 h 0 == 0 then sset h 0 0 else
  if (sget h 3) == (sget h 7) then
    let h := sset h (0) (2);
    h
  else
    if (if sget h (d11 + sget h 3) == 21 then 1 else sget h (d11 + sget h 3)) == 1 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      if (sget h (d11 + (sget h 3) + 0)) == 14 then
        let x := (sget h 3);
        let z40 := (sget h 12);
        let h := v8 h z40 x;
        if (sget h 22) == 0 then
          if (sget h 12) < d2 then
            let z40 := ((sget h 3) + 1);
            let h := v86 16777216 h z40;
            let z40 := (d7 + 8 * ((sget h 12)) + 0);
            let h := sset h z40 (x);
            let z41 := d9 + d10 + (v84 16777216 h (x + 1) 0 &&& 1023);
            let z40 := (d7 + 8 * ((sget h 12)) + 7);
            let h := sset h z40 (sget h z41);
            let h := sset h z41 ((sget h 12) + 1);
            let z40 := (d7 + 8 * ((sget h 12)) + 5);
            let z41 := ((sget h 27));
            let h := sset h z40 z41;
            let z40 := (d7 + 8 * ((sget h 12)) + 2);
            let h := sset h z40 (0);
            let h := sset h (4) (0);
            let h := sset h (8) (0);
            let h := sset h (9) (0);
            let h := sset h (11) (0);
            let h := sset h (30) (0);
            if (sget h (d11 + (sget h 3) + 0)) == 8 then
              let z40 := ((sget h 3) + 1);
              let h := sset h (3) z40;
              let h := v1 h 73 (0) (0);
              let h := v1 h 61 (0) (0);
              h
            else
              let h := v1 h 66 (0) (0);
              h
          else
            sset h 0 0
        else
          sset h 0 0
      else
        sset h 0 0
    else
      sset h 0 0

@[par_abs] theorem v127_abs (h : SB) (a : UInt64) (b : UInt64) : C.v127 (abs h) a b = abs (v127 h a b) := by
  unfold C.v127 v127
  simp only [par_abs]

def v128 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 6 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 62 (0) (0);
    let h := v1 h 4 (0) (0);
    let h := v1 h 61 (0) (0);
    h
  else
    let z40 := (sget h 3);
    let h := v94 h z40;
    let z21 := sget h 31;
    let w := z21;
    if w == 0 then
      sset h 0 0
    else
      if w == 3 then
        if (sget h (d11 + (sget h 3) + 1)) == 38 then
          let z40 := ((sget h 3) + k1 + k1);
          let h := sset h (3) z40;
          let h := sset h (25) (w);
          let h := v1 h 62 (0) (0);
          h
        else
          sset h 0 0
      else
      let z40 := ((sget h 3) + k1);
      let h := sset h (3) z40;
      let h := sset h (25) (w);
      let h := v1 h 62 (0) (0);
      h

@[par_abs] theorem v128_abs (h : SB) (a : UInt64) (b : UInt64) : C.v128 (abs h) a b = abs (v128 h a b) := by
  unfold C.v128 v128
  simp only [par_abs]

def v129 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == k41 then
    let x := (sget h 25);
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 63 (x) (0);
    let h := v1 h 61 (0) (0);
    h
  else
    h

@[par_abs] theorem v129_abs (h : SB) (a : UInt64) (b : UInt64) : C.v129 (abs h) a b = abs (v129 h a b) := by
  unfold C.v129 v129
  simp only [par_abs]

def v130 (h : SB) (a b : UInt64) : SB :=
  let z40 := (sget h 25);
  v10 16777216 h a z40 0

@[par_abs] theorem v130_abs (h : SB) (a : UInt64) (b : UInt64) : C.v130 (abs h) a b = abs (v130 h a b) := by
  unfold C.v130 v130
  simp only [par_abs]

def v131 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 6 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let z40 := ((sget h 4));
    let h := v1 h 67 z40 (0);
    h
  else
    if (sget h (d11 + (sget h 3) + 0)) == 8 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      let h := v1 h 70 (0) (0);
      let h := v1 h 61 (0) (0);
      h
    else
      sset h 0 0

@[par_abs] theorem v131_abs (h : SB) (a : UInt64) (b : UInt64) : C.v131 (abs h) a b = abs (v131 h a b) := by
  unfold C.v131 v131
  simp only [par_abs]

def v132 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 14 then
    let x := (sget h 3);
    let z40 := ((sget h 3) + 1);
    let h := v86 16777216 h z40;
    let h := v6 h x 0 0;
    let h := v1 h 67 (a) (0);
    h
  else
    if (sget h (d11 + (sget h 3) + 0)) == 8 then
      let z40 := ((sget h 3) + 1);
      let h := sset h (3) z40;
      if a < (sget h 4) then
        let h := v1 h 66 (0) (0);
        let h := v1 h 68 (a) ((sget h 4) - a);
        let h := v1 h 4 (0) (0);
        let h := v1 h 61 (0) (0);
        h
      else
        sset h 0 0
    else
      sset h 0 0

@[par_abs] theorem v132_abs (h : SB) (a : UInt64) (b : UInt64) : C.v132 (abs h) a b = abs (v132 h a b) := by
  unfold C.v132 v132
  simp only [par_abs]

def v201 : Nat → SB → UInt64 → UInt64
  | 0, h, i => 0
  | n + 1, h, i =>
    if i == 0 then 0
    else if sget h (d9 + 4*(i - 1) + 3) == 1 then 1
    else v201 n h (i - 1)

@[par_abs] theorem v201_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64), C.v201 n (abs a0) a1 = v201 n a0 a1
  | 0, a0, a1 => by
    simp only [C.v201, v201, par_abs]
  | n + 1, a0, a1 => by
    simp only [C.v201, v201, par_abs, v201_abs n]

def v304 (h : SB) (a : UInt64) : UInt64 := if v303 h (sget h 12) == 1 then 1 else v201 16777216 h a

@[par_abs] theorem v304_abs (h : SB) (a : UInt64) : C.v304 (abs h) a = v304 h a := by
  unfold C.v304 v304
  simp only [par_abs]

def v211 (h : SB) (w n1 : UInt64) : SB :=
  let j := (sget h 27);
  if j < d8 then
    let h := sset h (d6 + j) (w);
    let h := sset h (27) (j + 1);
    let z40 := (d7 + 8 * ((sget h 12)) + 2);
    let z41 := ((sget h (d7 + 8 * ((sget h 12)) + 2)) + 1 - n1);
    let h := sset h z40 z41;
    let h := sset h (z40 + 4) ((sget h (z40 + 4)) + 1);
    h
  else
    sset h 0 0

@[par_abs] theorem v211_abs (h : SB) (w : UInt64) (n1 : UInt64) : C.v211 (abs h) w n1 = abs (v211 h w n1) := by
  unfold C.v211 v211
  simp only [par_abs]

def v133 (h : SB) (a b : UInt64) : SB :=
  if a == (sget h 4) then
    h
  else
    let w := (sget h 25);
    let g := if w == 3 then (if b == 1 then k0 else (if v304 h a == 0 then k1 else k0)) else k0;
    if g == 1 then sset h 0 0 else
    let i1 := if w == 3 then (if b == 1 then v304 h a else 1) else 1;
    let n1 := if i1 == 0 then k1 else k0;
    let z40 := ((sget h 11));
    let h := sset h (d9 + 4*a + 1) z40;
    let h := sset h (d9 + 4*a + 2) (w);
    let h := sset h (d9 + 4*a + 3) n1;
    let h := v9 h (w);
    let z21 := sget h 31;
    let z40 := ((sget h 11) + (z21) - (z21 * n1));
    if 1048575 < z40 then sset h 0 0 else
    let h := sset h (11) z40;
    let h := v211 h w n1;
    let h := v1 h 68 (a + 1) b;
    h

@[par_abs] theorem v133_abs (h : SB) (a : UInt64) (b : UInt64) : C.v133 (abs h) a b = abs (v133 h a b) := by
  unfold C.v133 v133
  simp only [par_abs]

def v134 (h : SB) (a b : UInt64) : SB :=
  let z40 := (d7 + 8 * ((sget h 12)) + 1);
  let z41 := ((sget h 11));
  let h := sset h z40 z41;
  let z40 := (d7 + 8 * ((sget h 12)) + 3);
  let z41 := ((sget h 25));
  let h := sset h z40 z41;
  let z40 := (d7 + 8 * ((sget h 12)) + 4);
  let h := sset h z40 (0);
  if (sget h (d11 + (sget h 3) + 0)) == 9 then
    let z40 := ((sget h 3) + 1);
    let h := sset h (3) z40;
    let h := v1 h 80 (0) (0);
    let h := v1 h 1 (0) (0);
    h
  else
    sset h 0 0

@[par_abs] theorem v134_abs (h : SB) (a : UInt64) (b : UInt64) : C.v134 (abs h) a b = abs (v134 h a b) := by
  unfold C.v134 v134
  simp only [par_abs]

def v203 : Nat → SB → UInt64 → UInt64 → UInt64
  | 0, h, s1, c => 0
  | n + 1, h, s1, c =>
    if c == 0 then 0
    else if sget h (d6 + s1 + c - 1) == 3 then 1
    else v203 n h s1 (c - 1)

@[par_abs] theorem v203_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.v203 n (abs a0) a1 a2 = v203 n a0 a1 a2
  | 0, a0, a1, a2 => by
    simp only [C.v203, v203, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v203, v203, par_abs, v203_abs n]

def v305 (h : SB) (s c : UInt64) : UInt64 := if v303 h (sget h 12) == 1 then 1 else v203 16777216 h s c

@[par_abs] theorem v305_abs (h : SB) (s : UInt64) (c : UInt64) : C.v305 (abs h) s c = v305 h s c := by
  unfold C.v305 v305
  simp only [par_abs]

def v200 (h : SB) (w n1 : UInt64) : SB :=
  let f := d7 + 8 * sget h 12;
  let j := sget h 27;
  let a := sget h (f+2);
  let b6 := sget h (f+6);
  if j < d8 then
    let h := sset h (d6+j) w;
    let h := sset h 27 (j+1);
    sset (sset h (f+2) (a + 1 - n1)) (f+6) (b6 + 1)
  else sset h 0 0

@[par_abs] theorem v200_abs (h : SB) (w : UInt64) (n1 : UInt64) : C.v200 (abs h) w n1 = abs (v200 h w n1) := by
  unfold C.v200 v200
  simp only [par_abs]

def v136 (h : SB) (a b : UInt64) : SB :=
  let p := sget h 3;
  let f := d7 + 8 * sget h 12;
  let w := sget h 25;
  if sget h (d11+p) == k42 then
    let s1 := sget h (f+5);
    let c1 := (sget h 27) - s1;
    let i1 := if w == 3 then v305 h s1 c1 else 1;
    let n1 := if i1 == 0 then k1 else k0;
    let q := sget h (f+1);
    let h := v9 h w;
    let z := sget h 31;
    if 1048575 < q + z - z * n1 then sset h 0 0 else
    let h := sset h (f+1) (q + z - z * n1);
    let h := v200 h w n1;
    let h := sset h 3 (p+1);
    let h := v1 h 74 0 0;
    v1 h 61 0 0
  else v1 h 75 0 0

@[par_abs] theorem v136_abs (h : SB) (a : UInt64) (b : UInt64) : C.v136 (abs h) a b = abs (v136 h a b) := by
  unfold C.v136 v136
  simp only [par_abs]

def v135 (h : SB) (a b : UInt64) : SB :=
  let p := sget h 3;
  let f := d7 + 8 * sget h 12;
  if sget h (d11+p) == 9 then v134 h 0 0 else
  if sget h (d11+p) == k42 then
    let h := sset h (f+1) 0;
    v136 h 0 0
  else sset h 0 0

@[par_abs] theorem v135_abs (h : SB) (a : UInt64) (b : UInt64) : C.v135 (abs h) a b = abs (v135 h a b) := by
  unfold C.v135 v135
  simp only [par_abs]

def v217 : Nat → SB → UInt64 → UInt64 → UInt64
  | 0, h, p, j => j
  | n + 1, h, p, j =>
    if sget h (d11 + p) == 14 then
      let q := y1 h p;
      if sget h (d11 + q) == k40 then v217 n h (q + 1) (j + 1) else j
    else j

@[par_abs] theorem v217_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64), C.v217 n (abs a0) a1 a2 = v217 n a0 a1 a2
  | 0, a0, a1, a2 => by
    simp only [C.v217, v217, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v217, v217, par_abs, v217_abs n]

def v214 (h : SB) (a b : UInt64) : SB :=
  if sget h (d11 + (sget h 3)) == k43 then
    let h := sset h 3 ((sget h 3) + 1);
    let h := sset h 4 0;
    let h := sset h 32 1;
    if sget h (d7 + 8 * (sget h 12) + 4) == 1 then v1 h 78 a 1 else v1 h 76 a 1
  else sset h 0 0

@[par_abs] theorem v214_abs (h : SB) (a : UInt64) (b : UInt64) : C.v214 (abs h) a b = abs (v214 h a b) := by
  unfold C.v214 v214
  simp only [par_abs]

def v137 (h : SB) (a b : UInt64) : SB :=
  let f := d7 + 8 * sget h 12;
  let h := sset h (f+3) (sget h 25);
  let h := sset h 11 (sget h (f+1));
  let j := v217 16777216 h ((sget h 3) + 1) 0;
  let s := d6 + sget h (f+5);
  if 1 < sget h (f+6) then
    if j < sget h (f+6) then
      if sget h (s + j) == 4 then
        let h := sset h (f+4) (j + 1);
        v214 (v206 16777216 h s j) 0 0
      else sset h 0 0
    else sset h 0 0
  else sset h 0 0

@[par_abs] theorem v137_abs (h : SB) (a : UInt64) (b : UInt64) : C.v137 (abs h) a b = abs (v137 h a b) := by
  unfold C.v137 v137
  simp only [par_abs]

def v213 (h : SB) (a b : UInt64) : SB :=
  let x := sget h 3;
  let t := sget h (d11+x);
  let h := sset h 3 (x+1);
  if b < sget h (d7 + 8 * (sget h 12) + 6) then
    if t == k40 then v1 h 76 a b else sset h 0 0
  else if t == k44 then
    if a == 0 then
      let h := v1 h 77 0 0;
      v1 h 1 0 0
    else
      let h := v1 h 80 0 0;
      let h := v1 h 79 0 0;
      v1 h 1 0 1
  else sset h 0 0

@[par_abs] theorem v213_abs (h : SB) (a : UInt64) (b : UInt64) : C.v213 (abs h) a b = abs (v213 h a b) := by
  unfold C.v213 v213
  simp only [par_abs]

def v212 (h : SB) (a b : UInt64) : SB :=
  let p := sget h 3;
  if a == 0 then
    if sget h (d11+p) == 5 then
      let h := v87 h p;
      if sget h 31 == 0 then v213 (sset h 3 (p + 9)) a b else sset h 0 0
    else sset h 0 0
  else
  if sget h (d11+p) == 14 then
    let h := v86 16777216 h (p+1);
    let h := v7 16777216 h (sget h 4) p;
    if sget h 21 == 0 then
      let h := v6 h p 0 0;
      let q := sget h 3;
      if sget h (d11+q) == 10 then
        if sget h (d11+q+1) == 5 then
          let h := v87 h (q+1);
          if sget h 31 == 1 then v213 (sset h 3 (q + 10)) a b else sset h 0 0
        else sset h 0 0
      else sset h 0 0
    else sset h 0 0
  else sset h 0 0

@[par_abs] theorem v212_abs (h : SB) (a : UInt64) (b : UInt64) : C.v212 (abs h) a b = abs (v212 h a b) := by
  unfold C.v212 v212
  simp only [par_abs]

def v138 (h : SB) (a b : UInt64) : SB :=
  let p := sget h 3;
  let f := d7 + 8 * sget h 12;
  let j := sget h (f+5);
  let w := sget h (d6+j+b);
  let s := sget h 32;
  let i1 := if w == 3 then v305 h j b else 1;
  let n1 := if i1 == 0 then k1 else k0;
  if sget h (d11+p) == 14 then
    let h := v86 16777216 h (p+1);
    let h := v7 16777216 h (sget h 4) p;
    if sget h 21 == 0 then
      let h := v6 h p s w;
      let h := sset h (d9 + 4 * ((sget h 4) - 1) + 3) n1;
      let h := v9 h w;
      let q := sget h 31;
      let h := sset h 32 (s + q - q * n1);
      if b + 1 == sget h (f+4) then
        let x := sget h 3;
        let h := sset h 3 (x+1);
        if sget h (d11+x) == k40 then v1 h 78 a (b+1) else sset h 0 0
      else v213 h a (b+1)
    else sset h 0 0
  else sset h 0 0

@[par_abs] theorem v138_abs (h : SB) (a : UInt64) (b : UInt64) : C.v138 (abs h) a b = abs (v138 h a b) := by
  unfold C.v138 v138
  simp only [par_abs]

def v139 (h : SB) (a b : UInt64) : SB :=
  if v216 (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3)) (sget h (d7 + 8 * ((sget h 12)) + 3)) == (sget h (d7 + 8 * ((sget h 12)) + 3)) + 1 then
    v214 (sset h 30 1) 1 0
  else
    sset h 0 0

@[par_abs] theorem v139_abs (h : SB) (a : UInt64) (b : UInt64) : C.v139 (abs h) a b = abs (v139 h a b) := by
  unfold C.v139 v139
  simp only [par_abs]

def v140 (h : SB) (a b : UInt64) : SB :=
  if v216 (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3)) (sget h (d7 + 8 * ((sget h 12)) + 3)) == (sget h (d7 + 8 * ((sget h 12)) + 3)) + 1 then
    let z40 := ((sget h (d7 + 8 * ((sget h 12)) + 3)));
    v5 h (10) (0) (0) z40 (0) (2)
  else
    sset h 0 0

@[par_abs] theorem v140_abs (h : SB) (a : UInt64) (b : UInt64) : C.v140 (abs h) a b = abs (v140 h a b) := by
  unfold C.v140 v140
  simp only [par_abs]

def v218 (h : SB) (p : UInt64) : UInt64 :=
  if sget h (d11 + (p + 1)) == 1 then (let c := sget h (d11 + (p + 2)); if c == 64 then 2 else if c == 38 then 2 else 0) else 0

@[par_abs] theorem v218_abs (h : SB) (p : UInt64) : C.v218 (abs h) p = v218 h p := by
  unfold C.v218 v218
  simp only [par_abs]

def v141 (h : SB) (a b : UInt64) : SB :=
  if (sget h 8) == 1 then
    if v216 (sget h ((d5 + 8 * (sget h (d3 + (sget h 8) - 1))) + 3)) (sget h (d7 + 8 * ((sget h 12)) + 3)) == (sget h (d7 + 8 * ((sget h 12)) + 3)) + 1 then
      let z := (sget h (d3 + (sget h 8) - 1));
      let zi := if sget h ((d5 + 8*z) + 0) == 2 then if sget h ((d5 + 8*z) + 2) == 0 then k1 else k0 else k0;
      if zi == 1 then sset h 0 0 else
      let q := (sget h (d7 + 8 * ((sget h 12)) + 1));
      let w := (sget h 11);
      let t := if sget h (d7 + 8 * ((sget h 12)) + 4) == 0 then v218 h (sget h (d7 + 8 * ((sget h 12)))) else k1;
      let z40 := ((sget h (d7 + 8 * ((sget h 12)) + 3)));
      let h := v9 h z40;
      let z21 := sget h 31;
      let r := (z21);
      let h := spush h (20);
      let z40 := ((sget h 12));
      let h := spush h z40;
      let h := spush h (q);
      let h := spush h (w);
      let h := spush h (t);
      let h := spush h (r);
      let h := v1 h 83 (0) (0);
      let h := v1 h 81 (z) (0);
      h
    else
      sset h 0 0
  else
    sset h 0 0

@[par_abs] theorem v141_abs (h : SB) (a : UInt64) (b : UInt64) : C.v141 (abs h) a b = abs (v141 h a b) := by
  unfold C.v141 v141
  simp only [par_abs]

def v142 (h : SB) (a b : UInt64) : SB :=
  let t := (sget h ((d5 + 8*a) + 0));
  let x := (sget h ((d5 + 8*a) + 1));
  let y := (sget h ((d5 + 8*a) + 2));
  let z := (sget h ((d5 + 8*a) + 5));
  let n := (sget h ((d5 + 8*a) + 6));
  let r := if t == 9 then if x < 4 then k1 else k0 else k0;
  let z2 := sget h ((d5 + 8*z) + 7);
  let c8 := if t == 8 then v205 16777216 h z n 0 else k0;
  let c6 := if t == 6 then v205 16777216 h z n 0 else k0;
  let n6 := n - c6;
  let e2 := if t == 6 then if n6 == 1 then (if n == 1 then k0 else k1) else k0 else k0;
  if e2 == 1 then v1 h 82 z n
  else
    let h := spush h (t);
    let h := if t == 6 then spush h n6 else if t < 10 then spush h x else h;
    let h := if t == 2 then spush h y else if t == 5 then spush h y else if t == 8 then spush h (y - c8) else h;
    let z3 := if r == 1 then z2 else z;
    let n3 := if r == 1 then n - 1 else n;
    v1 h 82 z3 n3

@[par_abs] theorem v142_abs (h : SB) (a : UInt64) (b : UInt64) : C.v142 (abs h) a b = abs (v142 h a b) := by
  unfold C.v142 v142
  simp only [par_abs]

def v143 (h : SB) (a b : UInt64) : SB :=
  if b == 0 then
    h
  else
    let x := (sget h ((d5 + 8*a) + 7));
    let r := if sget h ((d5 + 8*a) + 0) == 2 then if sget h ((d5 + 8*a) + 2) == 0 then k1 else k0 else k0;
    let h := v1 h 82 (x) (b - 1);
    if r == 1 then h else v1 h 81 (a) (0)

@[par_abs] theorem v143_abs (h : SB) (a : UInt64) (b : UInt64) : C.v143 (abs h) a b = abs (v143 h a b) := by
  unfold C.v143 v143
  simp only [par_abs]

def v144 (h : SB) (a b : UInt64) : SB :=
  let h := spush h (21);
  let z40 := ((sget h 12) + 1);
  let h := sset h (12) z40;
  let h := v1 h 60 (0) (0);
  h

@[par_abs] theorem v144_abs (h : SB) (a : UInt64) (b : UInt64) : C.v144 (abs h) a b = abs (v144 h a b) := by
  unfold C.v144 v144
  simp only [par_abs]

def v204 (h : SB) (a b : UInt64) : SB :=
  if (sget h (d11 + (sget h 3) + 0)) == 7 then
    sset h 3 ((sget h 3) + 1)
  else
    if (sget h (d11 + (sget h 3) + 0)) == k40 then
      let h := sset h 3 ((sget h 3) + 1);
      let h := v1 h 42 0 0;
      let h := v1 h 90 0 0;
      v1 h 1 0 0
    else
      sset h 0 0

@[par_abs] theorem v204_abs (h : SB) (a : UInt64) (b : UInt64) : C.v204 (abs h) a b = abs (v204 h a b) := by
  unfold C.v204 v204
  simp only [par_abs]

def v96 (h : SB) (c a b : UInt64) : SB :=
  if c == 1 then v100 h a b else 
    if c == 2 then v101 h a b else 
    if c == 5 then v103 h a b else 
    if c == 3 then v104 h a b else 
    if c == 40 then v105 h a b else 
    if c == 4 then v106 h a b else 
    if c == 42 then v107 h a b else 
    if c == 6 then v108 h a b else 
    if c == 7 then v109 h a b else 
    if c == 8 then v110 h a b else 
    if c == 9 then v111 h a b else 
    if c == 41 then v112 h a b else 
    if c == 50 then v113 h a b else 
    if c == 51 then v114 h a b else 
    if c == 52 then v115 h a b else 
    if c == 11 then v116 h a b else 
    if c == 53 then v117 h a b else 
    if c == 12 then v118 h a b else 
    if c == 44 then v119 h a b else 
    if c == 43 then v120 h a b else 
    if c == 45 then v121 h a b else 
    if c == 47 then v122 h a b else 
    if c == 48 then v123 h a b else 
    if c == 46 then v124 h a b else 
    if c == 54 then v125 h a b else 
    if c == 55 then v126 h a b else 
    if c == 56 then v207 h a b else 
    if c == 60 then v127 h a b else 
    if c == 61 then v128 h a b else 
    if c == 62 then v129 h a b else 
    if c == 63 then v130 h a b else 
    if c == 66 then v131 h a b else 
    if c == 67 then v132 h a b else 
    if c == 68 then v133 h a b else 
    if c == 70 then v134 h a b else 
    if c == 73 then v135 h a b else 
    if c == 74 then v136 h a b else 
    if c == 75 then v137 h a b else 
    if c == 76 then v138 h a b else 
    if c == 77 then v139 h a b else 
    if c == 78 then v212 h a b else 
    if c == 79 then v140 h a b else 
    if c == 80 then v141 h a b else 
    if c == 81 then v142 h a b else 
    if c == 82 then v143 h a b else 
    if c == 83 then v144 h a b else
    if c == 90 then v204 h a b else sset h 0 0

@[par_abs] theorem v96_abs (h : SB) (c : UInt64) (a : UInt64) (b : UInt64) : C.v96 (abs h) c a b = abs (v96 h c a b) := by
  unfold C.v96 v96
  simp only [par_abs]

def v97 : Nat → SB → SB
  | 0, h => sset h 0 0
  | n + 1, h =>
    if sget h 0 == 1 then
      let g := sget h 5;
      if g == 0 then sset h 0 0 else
      let j := d1 + 3*(g - 1);
      let c := sget h j;
      let a := sget h (j + 1);
      let b := sget h (j + 2);
      let h := sset h 5 (g - 1);
      v97 n (v96 h c a b)
    else h

@[par_abs] theorem v97_abs : ∀ (n : Nat) (a0 : SB), C.v97 n (abs a0) = abs (v97 n a0)
  | 0, a0 => by
    simp only [C.v97, v97, par_abs]
  | n + 1, a0 => by
    simp only [C.v97, v97, par_abs, v97_abs n]

def v98 : Nat → SB → UInt64 → SB → SB
  | 0, h, j, o => snew
  | n + 1, h, j, o =>
    if j < ssize h then
      let v := sget h j;
      v98 n h (j + 1) (spush o v)
    else o

@[par_abs] theorem v98_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : SB), C.v98 n (abs a0) a1 (abs a2) = abs (v98 n a0 a1 a2)
  | 0, a0, a1, a2 => by
    simp only [C.v98, v98, par_abs]
  | n + 1, a0, a1, a2 => by
    simp only [C.v98, v98, par_abs, v98_abs n]

def v99 (x : SB) (b : UInt64) : SB :=
  let c := ssize x;
  let h := y14 16777216 x 0 (y15 snew);
  if ssize h == d11 + c then
    let h := sset h (7) (c);
    let h := sset h (0) (1);
    let h := spush h 0;
    let h := spush h (2);
    let h := v97 16777216 (v1 h 60 0 0);
    if (sget h 0) == 2 then
      if 0 < (sget h 12) then
        if b == 0 then v98 16777216 h (d11 + c + 1) snew else
          let j := d7 + 8*((sget h 12)-1);
          let x := sget h j;
          let u := sget h (j+5);
          if sget h (d11+x+2) == 109 then
            if sget h (d11+x+3) == 0 then
              if sget h (j+2) == 0 then
                if sget h (j+6) == 1 then
                  if sget h (d6+u) == 3 then
                    if sget h (j+3) == 3 then v98 16777216 h (d11+c+1) snew else snew
                  else snew
                else snew
              else snew
            else snew
          else snew
      else
        snew
    else
      snew
  else
    snew

@[par_abs] theorem v99_abs (x : SB) (b : UInt64) : C.v99 (abs x) b = abs (v99 x b) := by
  unfold C.v99 v99
  simp only [par_abs]

def y13 (x : SB) : SB := v99 x 0

@[par_abs] theorem y13_abs (x : SB) : C.y13 (abs x) = abs (y13 x) := by
  unfold C.y13 y13
  simp only [par_abs]

def y16 (x : SB) : SB := v99 x 1

@[par_abs] theorem y16_abs (x : SB) : C.y16 (abs x) = abs (y16 x) := by
  unfold C.y16 y16
  simp only [par_abs]

end CS
