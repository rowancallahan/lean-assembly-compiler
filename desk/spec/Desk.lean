-- SPDX-License-Identifier: GPL-2.0-only
/-! # The window manager as it is meant: read this first
Nothing here is compiled for the machine. That the programs in desk/nano do this is proved in desk/proofs. -/
namespace Desk
/-- what a pane shows: the number of a file, 0 for the list of files; and where in it: the line on top and how far to the right (`move`), the line chosen, or how large a picture is -/
structure Pane where
  what : Nat
  pos : Nat
  deriving DecidableEq
/-- the layout -/
inductive Tree where
  | pane (p : Pane)
  | beside (l r : Tree)
  | above (l r : Tree)
  deriving DecidableEq
/-- the time of the last tick, 16 bytes as the firmware gives them; which pane has the focus, counted from the left and from above; the layout -/
structure State where
  time : List UInt8
  focus : Nat
  tree : Tree
inductive Event where
  | key (k : Nat)
  | tick (time : List UInt8)
/-- what is known of the files: how many, with the list; of each one the kind (0 list, 1 clock, 2 picture, 3 text) and how many lines -/
structure Files where
  count : Nat
  kind : Nat → Nat
  lines : Nat → Nat
def list : Pane := ⟨0, 0⟩

/-! ## The layout -/
namespace Tree
/-- the panes, in their order -/
def panes : Tree → List Pane
  | pane p => [p]
  | beside l r | above l r => l.panes ++ r.panes
def count (t : Tree) : Nat := t.panes.length
/-- pane `i` becomes what `f` says -/
def change (f : Pane → Tree) : Tree → Nat → Tree
  | pane p, _ => f p
  | beside l r, i => if i < l.count then beside (l.change f i) r else beside l (r.change f (i - l.count))
  | above l r, i => if i < l.count then above (l.change f i) r else above l (r.change f (i - l.count))
/-- without pane `i`: its neighbour gets the room -/
def close : Tree → Nat → Tree
  | pane _, _ => pane list
  | beside l r, i => if l.count = 1 ∧ i = 0 then r else if r.count = 1 ∧ i = l.count then l else if i < l.count then beside (l.close i) r else beside l (r.close (i - l.count))
  | above l r, i => if l.count = 1 ∧ i = 0 then r else if r.count = 1 ∧ i = l.count then l else if i < l.count then above (l.close i) r else above l (r.close (i - l.count))
def swap (t : Tree) (i j : Nat) : Tree :=
  let p := t.panes.getD i list; let q := t.panes.getD j list
  (t.change (fun _ => pane q) i).change (fun _ => pane p) j
end Tree
structure Rect where
  (x y w h : Nat)
  deriving DecidableEq
/-- does pixel (`a`, `b`) lie in it? -/
def Rect.has (r : Rect) (a b : Nat) : Bool := (r.x ≤ a && a < r.x + r.w) && (r.y ≤ b && b < r.y + r.h)
/-- the rectangle of each pane, in their order, if the layout has the room `r` -/
def Tree.rects : Tree → Rect → List Rect
  | .pane _, r => [r]
  | .beside l q, r => l.rects ⟨r.x, r.y, r.w / 2, r.h⟩ ++ q.rects ⟨r.x + r.w / 2, r.y, r.w - r.w / 2, r.h⟩
  | .above l q, r => l.rects ⟨r.x, r.y, r.w, r.h / 2⟩ ++ q.rects ⟨r.x, r.y + r.h / 2, r.w, r.h - r.h / 2⟩

/-! ## Events -/
/-- in a text: `side` times 40 letters to the right, and the line `top` on top -/
def Pane.move (p : Pane) (side top : Nat) : Pane := ⟨p.what, side * 4096 + top⟩
/-- a pane gets a key -/
def Pane.key (F : Files) (p : Pane) (k : Nat) : Pane :=
  if F.kind p.what = 0 then      -- the list: j, k, Enter
    if k = 13 then ⟨p.pos + 1, 0⟩ else ⟨0, if k = 106 ∧ p.pos + 2 < F.count then p.pos + 1 else if k = 107 then p.pos - 1 else p.pos⟩
  else if k = 113 then ⟨0, p.what - 1⟩      -- q
  else if F.kind p.what = 2 then ⟨p.what, if k = 43 ∧ p.pos < 7 then p.pos + 1 else if k = 45 then p.pos - 1 else p.pos⟩      -- + -
  else if F.kind p.what = 3 then      -- a text: j k space b, and h l to the left and to the right
    let top := p.pos % 4096; let side := p.pos / 4096
    if k = 106 ∧ top + 1 < F.lines p.what then p.move side (top + 1) else if k = 107 then p.move side (top - 1) else if k = 32 ∧ top + 20 < F.lines p.what then p.move side (top + 20) else if k = 98 then p.move side (top - 20)
    else if k = 108 ∧ side < 14 then p.move (side + 1) top else if k = 104 then p.move (side - 1) top else p
  else p
/-- the manager's keys: Tab, Ctrl-V, Ctrl-S, Ctrl-W, Ctrl-X; all others go to the pane with the focus. The screen has `w` x `h` pixels -/
def next (F : Files) (w h : Nat) (s : State) : Event → State
  | .tick t => { s with time := t }
  | .key k =>
    let n := s.tree.count
    let r := (s.tree.rects ⟨0, 0, w, h⟩).getD s.focus ⟨0, 0, 0, 0⟩
    if k = 9 then { s with focus := if s.focus + 1 < n then s.focus + 1 else 0 }
    else if k = 22 then if n < 16 ∧ 80 ≤ r.w then { s with focus := s.focus + 1, tree := s.tree.change (fun p => .beside (.pane p) (.pane list)) s.focus } else s
    else if k = 19 then if n < 16 ∧ 80 ≤ r.h then { s with focus := s.focus + 1, tree := s.tree.change (fun p => .above (.pane p) (.pane list)) s.focus } else s
    else if k = 23 then { s with focus := if s.focus + 1 < n then s.focus else s.focus - 1, tree := s.tree.close s.focus }
    else if k = 24 then if n = 1 then s else let j := if s.focus + 1 < n then s.focus + 1 else 0; { s with focus := j, tree := s.tree.swap s.focus j }
    else { s with tree := s.tree.change (fun p => .pane (p.key F k)) s.focus }
/-- after many events, the first one first -/
def after (F : Files) (w h : Nat) (s : State) (es : List Event) : State := es.foldl (next F w h) s

/-! ## The picture -/
/-- a colour: red * 65536 + green * 256 + blue; what is above is not used -/
abbrev Colour := UInt64
/-- pixel (`a`, `b`) of a pane of `w` x `h` pixels. Every function of this kind can be a pane -/
abbrev Drawing := Nat → Nat → Nat → Nat → Colour
/-- the picture of a layout: `draw i` is what pane `i` draws, in its own rectangle, from its own corner on -/
def picture (draw : Nat → Drawing) (rs : List Rect) (a b : Nat) : Colour :=
  match rs.findIdx? (·.has a b) with
  | some i => let r := rs.getD i ⟨0, 0, 0, 0⟩; draw i r.w r.h (a - r.x) (b - r.y)
  | none => 0

/-- a pane with its frame, 2 pixels of the colour `c` around it, and its title, `g` lines with 2 lines of frame below: `inner` draws in what is left. Too small for that: only frame -/
def window (g : Nat) (c : Colour) (title : Nat → Nat → Nat → Colour) (inner : Drawing) : Drawing := fun w h a b =>
  if (w < 5 ∨ (b < 2 ∨ h ≤ b + 2)) ∨ (a < 2 ∨ w ≤ a + 2) then c
  else if b - 2 < g then title (w - 4) (a - 2) (b - 2) else if b - 2 < g + 2 then c else inner (w - 4) (h - 4 - g - 2) (a - 2) (b - 2 - g - 2)
def bright : Colour := 0x40A0FF
def dim : Colour := 0x303840

/-! ## The clock -/
/-- a font: the width and the height of a letter; how much (0 to 255) of pixel (`a`, `b`) of a letter is covered -/
structure Font where
  wide : Nat
  high : Nat
  ink : Nat → Nat → Nat → Nat
def digits2 (n : Nat) : List Nat := [48 + n / 10 % 10, 48 + n % 10]
/-- can these bytes be a time? As the firmware gives it: year (2 bytes), month, day, hour, minute, second, in the bounds of UEFI 2.10, 8.3. Before the first tick, and if the firmware's clock failed, all is 0 -/
def Sane (t : List UInt8) : Prop :=
  let n := fun i => (t.getD i 0).toNat; let y := n 0 + 256 * n 1
  ((1900 ≤ y ∧ y ≤ 9999) ∧ ((1 ≤ n 2 ∧ n 2 ≤ 12) ∧ (1 ≤ n 3 ∧ n 3 ≤ 31))) ∧ (n 4 < 24 ∧ (n 5 < 60 ∧ n 6 < 60))
instance (t) : Decidable (Sane t) := by unfold Sane; infer_instance
/-- hours, minutes, seconds; dashes if it is no time -/
def showTime (t : List UInt8) : List Nat :=
  let n := fun i => (t.getD i 0).toNat
  if Sane t then digits2 (n 4) ++ 58 :: digits2 (n 5) ++ 58 :: digits2 (n 6) else [45, 45, 58, 45, 45, 58, 45, 45]
def showDate (t : List UInt8) : List Nat :=
  let n := fun i => (t.getD i 0).toNat; let y := n 0 + 256 * n 1
  if Sane t then [48 + y / 1000 % 10, 48 + y / 100 % 10, 48 + y / 10 % 10, 48 + y % 10, 45] ++ digits2 (n 2) ++ 45 :: digits2 (n 3) else List.replicate 10 45
/-- pixel (`a`, `b`) of a line of letters, each pixel of the font `z` pixels wide and high: how much of it is covered -/
def lineInk (f : Font) (z : Nat) (s : List Nat) (a b : Nat) : Nat := if a / (z * f.wide) < s.length then f.ink (s.getD (a / (z * f.wide)) 0) (a / z % f.wide) (b / z) else 0
/-- where something `n` wide begins, in the middle of `m` -/
def middle (n m : Nat) : Nat := (m - n) / 2
/-- the time, twice as large as the font, in yellow; below it the date, in white -/
def clock (f : Font) (t : List UInt8) : Drawing := fun w h a b =>
  let y := middle (3 * f.high) h; let l := middle (16 * f.wide) w; let r := middle (10 * f.wide) w
  if y ≤ b ∧ b < y + 2 * f.high then (if a < l then 0 else UInt64.ofNat (lineInk f 2 (showTime t) (a - l) (b - y)) * 0x010100)
  else if y ≤ b ∧ b < y + 3 * f.high then (if a < r then 0 else UInt64.ofNat (lineInk f 1 (showDate t) (a - r) (b - y - 2 * f.high)) * 0x010101)
  else 0

/-! ## The bytes of a state -/
def node (k w s : Nat) : List UInt8 := [k.toUInt8, w.toUInt8, s.toUInt8, (s / 256).toUInt8]
def Tree.bytes : Tree → List UInt8
  | .pane p => node 0 p.what p.pos
  | .beside l r => node 1 0 0 ++ l.bytes ++ r.bytes
  | .above l r => node 2 0 0 ++ l.bytes ++ r.bytes
def pad (n : Nat) (l : List UInt8) : List UInt8 := l ++ List.replicate (n - l.length) 0
def State.bytes (s : State) : List UInt8 := pad 160 (s.time ++ s.focus.toUInt8 :: List.replicate 15 0 ++ s.tree.bytes)
/-- what the table of files must be like: the first entry is the list itself, and there is one more; at most 4095 lines in a file -/
structure Files.Good (F : Files) : Prop where
  first : F.kind 0 = 0
  some : 2 ≤ F.count
  few : F.count ≤ 256
  short : ∀ i, F.lines i ≤ 4095
/-- what every state that can be reached is like -/
structure State.Ok (F : Files) (s : State) : Prop where
  time : s.time.length = 16
  focus : s.focus < s.tree.count
  few : s.tree.count ≤ 16
  small : ∀ p ∈ s.tree.panes, p.what < F.count ∧ (p.pos < 65535 ∧ (F.kind p.what = 0 → p.pos + 1 < F.count))
end Desk
