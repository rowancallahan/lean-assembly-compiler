/- written by gen_sparse.py; do not edit -/
import Sparse
import X86K.JX86

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option autoImplicit false

namespace CS
open C (e101 e104 e105 e118 e119 e128 e13 e134 e140 e15 e2 e25 e3 e4 e5 e6 e7 e8 e9 e_0 e_14 e_4 e_6)

def e0 (c : SB) (i : UInt64) : UInt64 := sget c i

@[par_abs] theorem e0_abs (c : SB) (i : UInt64) : C.e0 (abs c) i = e0 c i := by
  unfold C.e0 e0
  simp only [par_abs]

def e20 (c : SB) (n i : UInt64) : UInt64 := if i < n then e25 (e0 c i) else 0

@[par_abs] theorem e20_abs (c : SB) (n : UInt64) (i : UInt64) : C.e20 (abs c) n i = e20 c n i := by
  unfold C.e20 e20
  simp only [par_abs]

def e21 (c : SB) (i : UInt64) : UInt64 :=
  let v := e0 c i;
  let k := e25 v;
  if k == 5 then e5 v else if k == 6 then e5 v else if 8 < k then (if k < 13 then e4 v else if k == 15 then e4 v else e2 v) else e2 v

@[par_abs] theorem e21_abs (c : SB) (i : UInt64) : C.e21 (abs c) i = e21 c i := by
  unfold C.e21 e21
  simp only [par_abs]

def e22 (c : SB) (i : UInt64) : UInt64 :=
  let v := e0 c i;
  let k := e25 v;
  if k == 13 then 0 else if 8 < k then (if k < 13 then e5 v else if k == 15 then e5 v else e4 v) else e4 v

@[par_abs] theorem e22_abs (c : SB) (i : UInt64) : C.e22 (abs c) i = e22 c i := by
  unfold C.e22 e22
  simp only [par_abs]

def e23 (c : SB) (i : UInt64) : UInt64 :=
  let v := e0 c i;
  let k := e25 v;
  if k == 1 then e6 v else if k == 4 then e6 v else if k == 7 then e6 v
  else if k == 2 then (v >>> 20) &&& e_4 else if k == 3 then (v >>> 20) &&& e_4
  else if k == 5 then e7 v else if k == 6 then e7 v
  else if k == 8 then e5 v
  else if k == 13 then e13 (e9 v)
  else if 8 < k then (if k < 13 then e13 (e8 v) else if k == 15 then e13 (e8 v) else 0) else 0

@[par_abs] theorem e23_abs (c : SB) (i : UInt64) : C.e23 (abs c) i = e23 c i := by
  unfold C.e23 e23
  simp only [par_abs]

def e24 (c : SB) (i : UInt64) : UInt64 := let v := e0 c i; if e25 v == 8 then e15 (e3 v) (v >>> 25) else 0

@[par_abs] theorem e24_abs (c : SB) (i : UInt64) : C.e24 (abs c) i = e24 c i := by
  unfold C.e24 e24
  simp only [par_abs]

def e133 (o : SB) (u y : UInt64) : SB := spush (spush o u) y

@[par_abs] theorem e133_abs (o : SB) (u : UInt64) (y : UInt64) : C.e133 (abs o) u y = abs (e133 o u y) := by
  unfold C.e133 e133
  simp only [par_abs]

def e132 (o : SB) (u y w : UInt64) : SB := spush (spush (spush o u) y) w

@[par_abs] theorem e132_abs (o : SB) (u : UInt64) (y : UInt64) (w : UInt64) : C.e132 (abs o) u y w = abs (e132 o u y w) := by
  unfold C.e132 e132
  simp only [par_abs]

def e103 (o : SB) (y : UInt64) : SB :=
  let o1 := e133 o (y &&& e_6) ((y >>> 8) &&& e_6);
  e133 o1 ((y >>> 16) &&& e_6) ((y >>> 24) &&& e_6)

@[par_abs] theorem e103_abs (o : SB) (y : UInt64) : C.e103 (abs o) y = abs (e103 o y) := by
  unfold C.e103 e103
  simp only [par_abs]

def e106 (o : SB) (p t b : UInt64) : SB := e132 o (e104 t b) p (e105 3 t b)

@[par_abs] theorem e106_abs (o : SB) (p : UInt64) (t : UInt64) (b : UInt64) : C.e106 (abs o) p t b = abs (e106 o p t b) := by
  unfold C.e106 e106
  simp only [par_abs]

def e107 (o : SB) (p t b f : UInt64) : SB :=
  let o1 := e132 o (e104 t b) p (e105 2 t 4);
  e103 (spush o1 (e134 b)) f

@[par_abs] theorem e107_abs (o : SB) (p : UInt64) (t : UInt64) (b : UInt64) (f : UInt64) : C.e107 (abs o) p t b f = abs (e107 o p t b f) := by
  unfold C.e107 e107
  simp only [par_abs]

def e108 (o : SB) (t b f : UInt64) : SB :=
  let o1 := e132 o (e104 t b) 15 182;
  e103 (e133 o1 (e105 2 t 4) (e134 b)) f

@[par_abs] theorem e108_abs (o : SB) (t : UInt64) (b : UInt64) (f : UInt64) : C.e108 (abs o) t b f = abs (e108 o t b f) := by
  unfold C.e108 e108
  simp only [par_abs]

def e109 (o : SB) (t b f : UInt64) : SB :=
  let o1 := e132 o (((t >>> 3) <<< 2) + (b >>> 3) + 64) 136 (e105 2 t 4);
  e103 (spush o1 (e134 b)) f

@[par_abs] theorem e109_abs (o : SB) (t : UInt64) (b : UInt64) (f : UInt64) : C.e109 (abs o) t b f = abs (e109 o t b f) := by
  unfold C.e109 e109
  simp only [par_abs]

def e110 (o : SB) (b f : UInt64) : SB :=
  let o1 := e132 o (e104 0 b) 199 (e105 2 0 4);
  e103 (e103 (spush o1 (e134 b)) f) 0

@[par_abs] theorem e110_abs (o : SB) (b : UInt64) (f : UInt64) : C.e110 (abs o) b f = abs (e110 o b f) := by
  unfold C.e110 e110
  simp only [par_abs]

def e111 (o : SB) (p x d : UInt64) : SB := e132 o (e104 0 d) p (e105 3 x d)

@[par_abs] theorem e111_abs (o : SB) (p : UInt64) (x : UInt64) (d : UInt64) : C.e111 (abs o) p x d = abs (e111 o p x d) := by
  unfold C.e111 e111
  simp only [par_abs]

def e112 (o : SB) (p x d y : UInt64) : SB := e103 (e111 o p x d) y

@[par_abs] theorem e112_abs (o : SB) (p : UInt64) (x : UInt64) (d : UInt64) (y : UInt64) : C.e112 (abs o) p x d y = abs (e112 o p x d y) := by
  unfold C.e112 e112
  simp only [par_abs]

def e113 (o : SB) (x d k : UInt64) : SB := spush (e111 o 193 x d) k

@[par_abs] theorem e113_abs (o : SB) (x : UInt64) (d : UInt64) (k : UInt64) : C.e113 (abs o) x d k = abs (e113 o x d k) := by
  unfold C.e113 e113
  simp only [par_abs]

def e114 (o : SB) (c y : UInt64) : SB := e103 (e133 o 15 (c + 128)) y

@[par_abs] theorem e114_abs (o : SB) (c : UInt64) (y : UInt64) : C.e114 (abs o) c y = abs (e114 o c y) := by
  unfold C.e114 e114
  simp only [par_abs]

def e115 (o : SB) (y k t : UInt64) : SB :=
  let w := (t >>> 3) <<< 5;
  e132 (e133 o 196 (225 - w)) 249 y (e105 3 k t)

@[par_abs] theorem e115_abs (o : SB) (y : UInt64) (k : UInt64) (t : UInt64) : C.e115 (abs o) y k t = abs (e115 o y k t) := by
  unfold C.e115 e115
  simp only [par_abs]

def e130 (o : SB) (d s : UInt64) : SB := e133 (e133 o (e104 d s) 15) 175 (e105 3 d s)

@[par_abs] theorem e130_abs (o : SB) (d : UInt64) (s : UInt64) : C.e130 (abs o) d s = abs (e130 o d s) := by
  unfold C.e130 e130
  simp only [par_abs]

def e116 (o : SB) (t : UInt64) : SB := e132 o ((t >>> 3) + 64) 255 (e105 3 4 t)

@[par_abs] theorem e116_abs (o : SB) (t : UInt64) : C.e116 (abs o) t = abs (e116 o t) := by
  unfold C.e116 e116
  simp only [par_abs]

def e135 (o : SB) (t y : UInt64) : SB :=
  let o1 := e132 o (e104 t 0) 141 (e105 0 t 5);
  e103 (spush (e103 o1 5) 233) y

@[par_abs] theorem e135_abs (o : SB) (t : UInt64) (y : UInt64) : C.e135 (abs o) t y = abs (e135 o t y) := by
  unfold C.e135 e135
  simp only [par_abs]

def e117 (o : SB) (q d g b : UInt64) : SB :=
  let o1 := e115 (e115 o 110 1 g) 110 2 b;
  let o2 := e115 (e115 (e115 o1 110 3 0) 110 4 3) 110 5 1;
  let o3 := e115 (e115 (e115 (e115 o2 110 6 2) 110 7 7) 126 1 0) 126 2 3;
  let o4 := e112 (e112 o3 199 0 2 0) 199 0 1 63;
  let o5 := e111 (e106 (e106 o4 1 2 2) 137 0 7) 211 5 7;
  let o6 := e106 (e114 (e106 o5 57 3 7) 2 17) 137 3 7;
  let o7 := e107 (e106 (e111 o6 211 4 7) 41 7 0) 141 2 2 1;
  let o8 := e114 (e112 (e107 o7 141 1 1 e_14) 129 7 1 e_14) 5 (e_0 - 56);
  let o9 := e115 (e115 (e115 o8 110 1 (q + q)) 126 3 0) 126 4 3;
  e115 (e115 (e115 (e115 o9 126 5 1) 126 6 2) 126 7 7) 126 1 d

@[par_abs] theorem e117_abs (o : SB) (q : UInt64) (d : UInt64) (g : UInt64) (b : UInt64) : C.e117 (abs o) q d g b = abs (e117 o q d g b) := by
  unfold C.e117 e117
  simp only [par_abs]

def e129 (z : SB) (t : UInt64) : UInt64 := sget z t

@[par_abs] theorem e129_abs (z : SB) (t : UInt64) : C.e129 (abs z) t = e129 z t := by
  unfold C.e129 e129
  simp only [par_abs]

def e141 (z o : SB) (i k g b x p : UInt64) : SB :=
  let t1 := e101 g;
  let t2 := e101 b;
  let t3 := e101 x;
  let h := e129 z i;
  if k == 1 then
    (if x == 0 then (if b == 0 then e106 o 49 t1 t1 else e106 o 137 t2 t1)
     else if b == 0 then e112 o 199 0 t1 x else e107 o 141 t1 t2 x)
  else if k == 2 then e113 (if g == b then o else e106 o 137 t2 t1) 4 t1 x
  else if k == 3 then e113 (if g == b then o else e106 o 137 t2 t1) 5 t1 x
  else if k == 4 then e107 o 139 t1 t2 x
  else if k == 7 then e108 o t1 t2 x
  else if k == 5 then (if g == 0 then e110 o t2 x else e107 o 137 t1 t2 x)
  else if k == 6 then e109 o t1 t2 x
  else if k == 8 then
    (if e119 p == 1 then
      (if g == x then
        (if g == b then e106 (e106 o 137 t2 t1) (e118 p) t3 t1
         else if p == 2 then e106 (e111 o 247 3 t1) 1 t2 t1 else e106 o (e118 p) t2 t1)
       else e106 (e106 o 137 t2 t1) (e118 p) t3 t1)
     else if p == 3 then
      (if g == x then (if g == b then e130 (e106 o 137 t2 t1) t1 t3 else e130 o t1 t2)
       else e130 (e106 o 137 t2 t1) t1 t3)
     else if p == 6 then e111 (e106 o 137 t2 t1) 211 4 t1
     else if p == 7 then e111 (e106 o 137 t2 t1) 211 5 t1
     else e117 o (if p == 9 then 1 else 0) t1 t2 t3)
  else if k == 13 then
    (if g == 0 then e103 (spush o 233) (e129 z (i + x) - (h + 5))
     else e135 o t1 (e129 z (i + x) - (h + 12)))
  else if k == 14 then e116 o t2
  else if b == 0 then e114 (e112 o 129 7 t1 0) (e128 k) (e129 z (i + x) - (h + 13))
  else e114 (e106 o 57 t2 t1) (e128 k) (e129 z (i + x) - (h + 9))

@[par_abs] theorem e141_abs (z : SB) (o : SB) (i : UInt64) (k : UInt64) (g : UInt64) (b : UInt64) (x : UInt64) (p : UInt64) : C.e141 (abs z) (abs o) i k g b x p = abs (e141 z o i k g b x p) := by
  unfold C.e141 e141
  simp only [par_abs]

def e120 (c : SB) (n i : UInt64) : UInt64 := e140 n i (e20 c n i) (e21 c i) (e22 c i) (e23 c i) (e24 c i)

@[par_abs] theorem e120_abs (c : SB) (n : UInt64) (i : UInt64) : C.e120 (abs c) n i = e120 c n i := by
  unfold C.e120 e120
  simp only [par_abs]

def e121 (c : SB) (n : UInt64) (z o : SB) (i : UInt64) : SB := e141 z o i (e20 c n i) (e21 c i) (e22 c i) (e23 c i) (e24 c i)

@[par_abs] theorem e121_abs (c : SB) (n : UInt64) (z : SB) (o : SB) (i : UInt64) : C.e121 (abs c) n (abs z) (abs o) i = abs (e121 c n z o i) := by
  unfold C.e121 e121
  simp only [par_abs]

def e122 : Nat → SB → UInt64 → UInt64 → SB → SB → SB
  | 0, c, n, i, z, o => snew
  | k + 1, c, n, i, z, o =>
    if i < n then
      if e120 c n i == 0 then snew else
      let o1 := e121 c n z o i;
      e122 k c n (i + 1) (spush z (ssize o1)) o1
    else if sget z n < 1073741824 then z else snew

@[par_abs] theorem e122_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : UInt64) (a3 : SB) (a4 : SB), C.e122 n (abs a0) a1 a2 (abs a3) (abs a4) = abs (e122 n a0 a1 a2 a3 a4)
  | 0, a0, a1, a2, a3, a4 => by
    simp only [C.e122, e122, par_abs]
  | n + 1, a0, a1, a2, a3, a4 => by
    simp only [C.e122, e122, par_abs, e122_abs n]

def e123 : Nat → SB → UInt64 → SB → UInt64 → SB → SB
  | 0, c, n, z, i, o => o
  | k + 1, c, n, z, i, o => if i < n then e123 k c n z (i + 1) (e121 c n z o i) else o

@[par_abs] theorem e123_abs : ∀ (n : Nat) (a0 : SB) (a1 : UInt64) (a2 : SB) (a3 : UInt64) (a4 : SB), C.e123 n (abs a0) a1 (abs a2) a3 (abs a4) = abs (e123 n a0 a1 a2 a3 a4)
  | 0, a0, a1, a2, a3, a4 => by
    simp only [C.e123, e123, par_abs]
  | n + 1, a0, a1, a2, a3, a4 => by
    simp only [C.e123, e123, par_abs, e123_abs n]

def e124 (c : SB) : SB :=
  let n := ssize c;
  if n == 0 then snew else if 262144 < n then snew else
  let z := e122 16777216 c n 0 (spush snew 0) snew;
  if ssize z == 0 then snew else e123 16777216 c n z 0 snew

@[par_abs] theorem e124_abs (c : SB) : C.e124 (abs c) = abs (e124 c) := by
  unfold C.e124 e124
  simp only [par_abs]

end CS
