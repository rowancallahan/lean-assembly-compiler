-- SPDX-License-Identifier: GPL-2.0-only
import Whole
/-! # The conditions of `screen_is` as something that can be computed
desk/test/Table.lean computes it for the files in the image. -/
namespace Desk
/-- the bytes from `p` on, found in one go; `slice` begins at the front for each of them -/
def cut (x : List UInt8) (p n : Nat) : List UInt8 := (x.drop p).take n
theorem cut_is (x : List UInt8) (p n : Nat) (h : p + n ≤ x.length) : cut x p n = slice x p n := by
  apply List.ext_getElem
  · rw [slice_len]; simp [cut]; omega
  · intro i h1 h2; rw [slice_len] at h2; simp [cut, slice, List.getElem_range', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p + i < x.length by omega)]
def textAt (x : List UInt8) (d f : Nat) : Bool :=
  let n := four x d; let b := d + 4 * n + 8
  (decide (512 ≤ d) && decide (b ≤ f)) && (decide (f ≤ x.length) && ((List.range' 0 (n + 1)).map (fun i => four x (d + 4 + 4 * i)) == begins b (fileLines [] (cut x b (f - b)))))
theorem textAt_is (x : List UInt8) (d f : Nat) (h : textAt x d f = true) : TextAt x d f := by
  simp only [textAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rw [cut_is _ _ _ (by omega)] at h4; exact ⟨h1, h2, h3, h4⟩
def fits (x : List UInt8) : Bool :=
  let T := four x 516; let n := four x 520
  ((decide (512 ≤ four x 512) && decide (512 ≤ T)) && decide (n ≤ 256)) && (List.range n).all fun i =>
    let k := (filesOf x).kind i; let d := four x (T + 20 * i + 12); let f := d + four x (T + 20 * i + 12 + 4)
    decide (512 ≤ four x (T + 20 * i + 4)) && (k == 0 || (k == 1 || (decide (512 ≤ d) && (k == 2 || (decide (f < 2 ^ 32) && textAt x d f)))))
theorem fits_is (x : List UInt8) (h : fits x = true) : Fit x := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi => (h4 i hi).1, fun i hi a b => ?_, fun i hi a b c => ?_⟩
  · rcases (h4 i hi).2 with e | e | e; exact absurd e a; exact absurd e b; exact e.1
  · rcases (h4 i hi).2 with e | e | e; exact absurd e a; exact absurd e b
    rcases e.2 with e | e; exact absurd e c; exact ⟨textAt_is _ _ _ e.2, e.1⟩
def setup (x : List UInt8) (w h : Nat) : Bool :=
  ((decide (528 ≤ x.length) && decide (x.length ≤ 1048576)) && (decide (four x 524 = x.length) && decide (4 ≤ four x 520))) && ((good x && fits x) && ((decide (four x 64 = w) && decide (four x 68 = h)) && (decide (four x 76 ≤ 1) && ((decide (80 ≤ w) && decide (w ≤ 5000)) && (decide (80 ≤ h) && decide (h ≤ 65535))))))
theorem setup_is (x : List UInt8) (w h : Nat) (s : setup x w h = true) : Setup x w h := by
  simp only [setup, Bool.and_eq_true, decide_eq_true_eq] at s
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, a9, ⟨b1, b2⟩, b3, b4⟩ := s
  exact ⟨a1, a2, a3, a5, fits_is x a6, a4, a7, a8, a9, ⟨b1, b2⟩, ⟨b3, b4⟩⟩
/-! ## No output is over nano's limit for a list, 2^21 bytes; `on_x86` (desk/x86.sh) wants this -/
theorem step_short (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (good : (filesOf x).Good) (ok : s.Ok (filesOf x)) (hw : w < 65536) (hh : h < 65536) : (Step.m x).length ≤ 2 ^ 21 := by
  rw [step_is x w h s H good ok hw hh, bytes_160 (next_ok good w h s ok _ (event_time x))]; decide
theorem paint_short (x : List UInt8) (w h : Nat) (s : State) (H : In x w h s) (ok : s.Ok (filesOf x)) (few : (filesOf x).count ≤ 256) (T : Texts x) (hw : w ≤ 5000) (hh : h < 65536) (hn : four x 100 ≤ 100) (hy : four x 96 + four x 100 ≤ h) : (Paint.m x).length ≤ 2 ^ 21 := by
  rw [paint_is x w h s H ok few T (by omega) hh _ _ rfl rfl hn hy, (line_of ..).1]
  exact Nat.le_trans (Nat.mul_le_mul hn (Nat.mul_le_mul_left 4 hw)) (by decide)
end Desk
