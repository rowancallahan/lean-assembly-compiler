-- SPDX-License-Identifier: GPL-2.0-only
import TextFile
/-! # What a pane shows of a picture, and of the list of files -/
namespace Desk
open Look
/-! ## A picture -/
/-- the number that these digits are -/
def value (r : Nat) (ds : Text) : Nat := ds.foldl (fun r d => r * 10 + (d.toNat - 48)) r
def Digits (ds : Text) : Prop := (1 ≤ ds.length ∧ ds.length ≤ 5) ∧ ∀ d ∈ ds, 48 ≤ d ∧ d < 58
/-- the bytes `t` are a picture as PPM has it: `P6`, how many pixels wide and high, 255; then `data`, red, green, blue of each pixel, line after line -/
def IsPicture (t : Text) (w h : Nat) (data : Text) : Prop := ∃ ds es : Text, (t = [80, 54, 10] ++ (ds ++ (32 :: (es ++ (10 :: 50 :: 53 :: 53 :: 10 :: data)))) ∧ data.length = 3 * (w * h)) ∧ ((Digits ds ∧ value 0 ds = w) ∧ (Digits es ∧ value 0 es = h))
/-- pixel (`i`, `j`) of it -/
def pixel (w : Nat) (data : Text) (i j : Nat) : Colour := let q := fun k => UInt64.ofNat (data.getD (3 * (w * j + i) + k) 0).toNat; q 0 * 65536 + q 1 * 256 + q 2
/-- **the picture in a pane**, each of its pixels `z` pixels wide and high, in the middle; black around it. If it is larger than the pane, its right and lower parts are cut -/
def picturePane (w h : Nat) (data : Text) (z : Nat) : Drawing := fun W H a b =>
  let l := middle (w * z) W; let t := middle (h * z) H
  if (t ≤ b ∧ (b - t) / z < h) ∧ (l ≤ a ∧ (a - l) / z < w) then pixel w data ((a - l) / z) ((b - t) / z) else 0
/-- **the same with a mark**: if a part is missing at the right or below, the last two columns of the picture, or the last lines of the pane, are red. A picture can have a red edge of its own: so red says that something may be missing, and no red that nothing is -/
def markedPane (w h : Nat) (data : Text) (z : Nat) : Drawing := fun W H a b => let t := middle (h * z) H
  if H < h * z ∧ H < b + 3 then 16711680 else if (t ≤ b ∧ (b - t) / z < h) ∧ ((W < w * z ∧ 2 ≤ W) ∧ W ≤ a + 2) then 16711680 else picturePane w h data z W H a b
/-! ## The list -/
/-- a line of letters in `w` pixels; if they do not fit, the last cell is a red `>` -/
def cutLine (f : Font) (s : Text) (c : Colour) (w a b : Nat) : Colour :=
  if w / f.wide < s.length ∧ w / f.wide ≤ a / f.wide + 1 then (if a / f.wide + 1 = w / f.wide ∨ w < f.wide then UInt64.ofNat (f.ink 62 (a % f.wide) b) * 65536 else 0)
  else if a / f.wide < s.length then UInt64.ofNat (f.ink (s.getD (a / f.wide) 0).toNat (a % f.wide) b) * c else 0
/-- how many files are above the pane: so many that the marked one is the last one in it, or none -/
def above (pos rows : Nat) : Nat := if pos < rows then 0 else pos + 1 - rows
/-- **the list**: in each line the name of a file, `name 1` first (0 is the list itself); the marked one yellow, all others white. Only whole lines -/
def listPane (f : Font) (name : Nat → Text) (count pos : Nat) : Drawing := fun w h a b =>
  let j := b / f.high + above pos (h / f.high) + 1
  if f.high * (b / f.high + 1) ≤ h ∧ j < count then cutLine f (name j) (if j = pos + 1 then 65792 else 65793) w a (b % f.high) else 0
end Desk
