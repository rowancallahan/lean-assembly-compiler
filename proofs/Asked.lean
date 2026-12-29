-- SPDX-License-Identifier: GPL-2.0-only
import Answering
/-! # From one answer of `step` to the next, whatever it wants, but a key -/
namespace Base
open Volumes (Volume)
open Step (kind payload state big4 call reply program fileEvent)
theorem reply_file (D : Disk) (o : List UInt8) (h : kind o = 1) : reply D o = eventOf D ((payload o).drop 4) (big4 (payload o)) := by unfold reply; dsimp only; rw [if_pos h]; rfl
theorem wide_bytes (path : Text) (h : 2 ≤ path.length) : wide path ↔ path.getD (path.length - 1) 0 = 47 ∧ path.getD (path.length - 2) 0 = 47 := by
  have e : path.drop (path.length - 2) = [path.getD (path.length - 2) 0, path.getD (path.length - 1) 0] := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2; simp at h2
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show path.length - 2 < path.length by omega)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show path.length - 1 < path.length by omega), show path.length - 2 + 1 = path.length - 1 by omega]
  unfold wide; rw [e, show txt "//" = [47, 47] by decide]; simp [h, and_comm]
/-- **`step` wants a file** -/
theorem file_ok {O L M cmd n s c v o out} (K : L.Ok) (R : Ours O) (T : Steady O M) (hv : (heads M.vols).length ≤ 1000) (hcmd : cmd.toNat + 1 < 2 ^ 55) (A : Answered (Rest L M s.drawn cmd) s c v o) (hr : Goes O n out s c v) (hk : kind o = 1) :
    Then O (Rest L M s.drawn (cmd + 1)) n out s.drawn (Step.around (theDisk O M) o) := by
  obtain ⟨k, hn, s1, c1, N, S, Tk, h7, d1, X1, hx⟩ := taken R (rest_calm K hv) A hr
  rcases hx with ⟨z, _⟩ | ⟨-, h3, hr⟩ | ⟨z, _⟩ | ⟨z, _⟩
  · rw [hk] at z; exact absurd z (by decide)
  rotate_left
  · rw [hk] at z; exact absurd z (by decide)
  · rw [hk] at z; exact absurd z (by decide)
  have hN := Tk.long; have r1 := Tk.room
  rw [Step.around, if_neg (by rw [hk]; decide), reply_file _ _ hk, ← d1]
  obtain ⟨w1, w2⟩ := wish o N.toNat hN h3 v (fun i i1 i2 => A.byte i i1 (by omega)) r1
  have h9 : c 9 = cmd := A.rest.2.2.1
  unfold Drive.open' at hr; dsimp only at hr
  have B1 := b4_view c v 389 5 rfl (by omega)
  rw [w1] at B1
  generalize Drive.b4 (seen c v) 389 = B at hr B1
  rw [← B1]
  have l4 : (N - 4).toNat = N.toNat - 4 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show 4 ≤ N.toNat; omega))]; rfl
  generalize hl : N - 4 = l at hr l4
  generalize hpath : (payload o).drop 4 = path at *
  have pl : path.length = l.toNat := by rw [← hpath, List.length_drop]; omega
  rw [g_seen _ _ 9 (by decide), show UInt64.toNat 9 = 9 from rfl, h9, oUT_eq, pTH_eq, eVE_eq, tXT_eq, show (1000000000 : UInt64) = LIM from rfl, ce_0, ce_b, ce_b, ce_b, cp_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  split at hr
  · rw [halt_app] at hr
    obtain ⟨_, m, _, g⟩ := run_more (d := s1.drawn) R.short (.ce 11 LIM) [.ce 10 0, .ce 9 (cmd + 1), .ce 32 B, .cp (0x200000 + 9) 0x1310000 l] Tk.holds ⟨by show UInt64.toNat 11 < 48; decide, fun _ => ⟨by show UInt64.toNat 10 < 48; decide, fun _ => ⟨by show UInt64.toNat 9 < 48; decide, fun _ => ⟨by show UInt64.toNat 32 < 48; decide, fun _ => ⟨.inl (by show CELLS + 384 ≤ low 0x1310000; decide), fun _ => trivial⟩⟩⟩⟩⟩ hr
    exact (halts _ g).elim
  rename_i q
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, lt64, UInt64.reduceToNat] at q
  have c31 : ∀ {c2 : Cells} {w : Mem}, Fixed L M s1.drawn w c2 → Drive.g (seen c v) 31 = c2 31 := fun F => by
    rw [g_seen _ _ 31 (by decide)]; exact UInt64.toNat_inj.1 (A.rest.2.1.long.trans F.long.symm)
  have cm : (cmd + 1).toNat = cmd.toNat + 1 := by rw [UInt64.toNat_add, show UInt64.toNat 1 = 1 from rfl]; omega
  have le : l = UInt64.ofNat path.length := UInt64.toNat_inj.1 (by rw [← pl]; simp; omega)
  -- the last two bytes of the path are looked at
  have view : ∀ i < path.length, ∀ a : UInt64, a.toNat = 393 + i → (rd (seen c v) a == 47) = decide (path.getD i 0 = 47) := fun i hi a ha => by
    rw [rd_view c v a (9 + i) (by omega)]
    have := w2 (i + 4) (by omega) (by omega) (by omega)
    rw [show 5 + (i + 4) = 9 + i by omega, show i + 4 - 4 = i by omega] at this; rw [this, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, Path.same8]
  have W : (decide (1 < l) && rd (seen c v) (392 + l) == 47 && rd (seen c v) (391 + l) == 47) = decide (wide path) := by
    by_cases h2 : 2 ≤ path.length
    · rw [view (path.length - 1) (by omega) (392 + l) (by rw [UInt64.toNat_add, show UInt64.toNat 392 = 392 from rfl]; omega), view (path.length - 2) (by omega) (391 + l) (by rw [UInt64.toNat_add, show UInt64.toNat 391 = 391 from rfl]; omega),
        show decide (1 < l) = true from decide_eq_true (by rw [lt64]; show 1 < l.toNat; omega), Bool.true_and, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact (wide_bytes path h2).symm
    · rw [show decide (1 < l) = false from decide_eq_false (by rw [lt64]; show ¬1 < l.toNat; omega), Bool.false_and, Bool.false_and]; exact (decide_eq_false fun z => h2 z.1).symm
  rw [W] at hr
  by_cases w : wide path
  · rw [if_pos (decide_eq_true w), look_app] at hr
    obtain ⟨m, hm, s2, c2, d2, H2, D2, u10, u32, up, g⟩ := opened K R hv (by omega) Tk h3 path hpath.symm (by omega) l B pl.symm _ hr
    rw [show l - 1 = UInt64.ofNat path.dropLast.length from UInt64.toNat_inj.1 (by rw [List.length_dropLast, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by have := w.1; show 1 ≤ l.toNat; omega))]; simp; omega)] at g
    rw [← d1, ← d2] at D2
    have := wide_ok K R T hv (by omega) H2 D2 u10 u32 (by omega) (c31 (by have := D2.fixed; rw [d2] at this; exact this)) (by omega) up w g
    rw [d2] at this; exact this.more (by omega)
  · rw [if_neg (by simpa using w), look_app] at hr
    obtain ⟨m, hm, s2, c2, d2, H2, D2, u10, u32, up, g⟩ := opened K R hv (by omega) Tk h3 path hpath.symm (by omega) l B pl.symm _ hr
    rw [le] at g
    rw [← d1, ← d2] at D2
    have := plain_ok K R T hv (by omega) H2 D2 u10 u32 (by omega) (c31 (by have := D2.fixed; rw [d2] at this; exact this)) (by omega) up w g
    rw [d2] at this; exact this.more (by omega)
end Base
