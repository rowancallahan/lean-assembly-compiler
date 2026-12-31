-- SPDX-License-Identifier: GPL-2.0-only
-- step: a state and an event -> the next state
-- Input: see desk.lean. Output: the state, 160 bytes: the time (16, as the firmware gives it), the focus, 15 zeros, the tree, zeros
-- stdin: yes
-- lib: tree
def cpy : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, e, o => o
  | n + 1, x, p, e, o => if p < e then cpy n x (p + 1) e (put o (rd x p)) else o
def node (x : List UInt8) (k w s : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put o k) w) s) (s >>> 8)
def zeros : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, e, o => o
  | n + 1, x, e, o => if 0 < e then zeros n x (e - 1) (put o 0) else o
-- the time stays; the focus is f
def head (x : List UInt8) (f : UInt64) : List UInt8 := zeros 15 x 15 (put (cpy 16 x 128 144 []) f)
/- ---- the manager's keys. t: where the pane with the focus is, e: the end of the tree -/
-- the pane at t: its width * 65536 + its height
def room : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, w, h, t => 0
  | n + 1, x, p, w, h, t =>
    if rd x p == 0 then w * 65536 + h else
    let q := skip 31 x (p + 4);
    if rd x p == 1 then (if t < q then room n x (p + 4) (w / 2) h t else room n x q (w - w / 2) h t)
    else if t < q then room n x (p + 4) w (h / 2) t else room n x q w (h - h / 2) t
def split (x : List UInt8) (k f t e : UInt64) : List UInt8 :=
  cpy 124 x (t + 4) e (node x 0 0 0 (cpy 4 x t (t + 4) (node x k 0 0 (cpy 124 x 160 t (head x (f + 1))))))
-- the tree at p without the pane at t
def shut : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, t, o => o
  | n + 1, x, p, t, o =>
    let q := skip 31 x (p + 4);
    let r := skip 31 x q;
    if p + 4 == t then cpy 124 x q r o else
    if q == t then cpy 124 x (p + 4) q o else
    if t < q then cpy 124 x q r (shut n x (p + 4) t (cpy 4 x p (p + 4) o)) else shut n x q t (cpy 124 x p q o)
def swap (x : List UInt8) (g a b e : UInt64) : List UInt8 :=
  cpy 124 x (b + 4) e (cpy 4 x a (a + 4) (cpy 124 x (a + 4) b (cpy 4 x b (b + 4) (cpy 124 x 160 a (head x g)))))
/- ---- the keys of a pane: a function from what it shows, its position and a key to a node -/
def list (x : List UInt8) (s k : UInt64) (o : List UInt8) : List UInt8 :=
  if k == 13 then node x 0 (s + 1) 0 o else
  node x 0 0 (if k == 106 && s + 2 < l4 x 520 then s + 1 else if k == 107 && 0 < s then s - 1 else s) o
-- s: the line on top, and 4096 for each 40 letters to the right
def text (x : List UInt8) (w s k : UInt64) (o : List UInt8) : List UInt8 :=
  let n := l4 x (l4 x (ent x w + 12));
  let t := s % 4096;
  node x 0 w (if k == 106 && t + 1 < n then s + 1 else if k == 107 && 0 < t then s - 1 else if k == 32 && t + 20 < n then s + 20 else if k == 98 then (if t < 20 then s - t else s - 20) else
    if k == 108 && s < 57344 then s + 4096 else if k == 104 && 4096 ≤ s then s - 4096 else s) o
def pane (x : List UInt8) (t k : UInt64) (o : List UInt8) : List UInt8 :=
  let w := rd x (t + 1);
  let s := l2 x (t + 2);
  let c := kind x t;
  if c == 0 then list x s k o else
  if k == 113 then node x 0 0 (w - 1) o else
  if c == 2 then node x 0 w (if k == 43 && s < 7 then s + 1 else if k == 45 && 0 < s then s - 1 else s) o else
  if c == 3 then text x w s k o else node x 0 w s o
def key (x : List UInt8) (k f t e : UInt64) : List UInt8 :=
  let c := (e - 156) / 8;
  if k == 9 then cpy 124 x 160 e (head x (if f + 1 < c then f + 1 else 0)) else
  if k == 22 || k == 19 then
    let r := room 31 x 160 (l4 x 64) (l4 x 68) t;
    if c < 16 && 80 ≤ (if k == 22 then r / 65536 else r % 65536) then split x (if k == 22 then 1 else 2) f t e else cpy 124 x 160 e (head x f)
  else if k == 23 then (if c == 1 then node x 0 0 0 (head x 0) else shut 31 x 160 t (head x (if f + 1 < c then f else f - 1))) else
  if k == 24 then (if c == 1 then cpy 124 x 160 e (head x f) else
    if f + 1 < c then swap x (f + 1) t (spot 31 x 160 (f + 1)) e else swap x 0 (spot 31 x 160 0) t e) else
  cpy 124 x (t + 4) e (pane x t k (cpy 124 x 160 t (head x f)))
def m (x : List UInt8) : List UInt8 :=
  let f := rd x 144;
  if rd x 32 == 1 then cpy 144 x 144 288 (cpy 16 x 40 56 []) else
  let o := key x (l2 x 24) f (spot 31 x 160 f) (skip 31 x 160);
  zeros 160 x (160 - len o) o
