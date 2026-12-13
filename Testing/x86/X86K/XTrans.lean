/- The program proof of the J → x86-64 translator `C.e124` (X86K/JX86.lean) against the image spec (X86K/XImg.lean):
on Gen's word buffer of a J program `C` (`C.map encG`, every instruction `JOK`), a non-empty result is the image's
code and the program is well formed (`e124_img`).  The accessor layer is JArm's (`jArmBits`, Nano/Run/JArmInst.lean);
pass 1 (`e122`) computes the offset table `ztab C`, pass 2 (`e123`) emits the blocks `xb (ztab C)`. -/
import X86K.XImg
import Nano.Run.JArmInst
import Nano.Run.JArmCand
import Nano.Base.U64
set_option autoImplicit false
namespace X86K
open Proven.Top JT SimW CallProbe

theorem bget_enc (C : List J) {i : Nat} (hi : i < C.length) (hn : C.length < 2 ^ 50) : bget (C.map encG) i.toUInt64 = encG C[i] := by
  unfold bget
  rw [U64.toU_toNat _ (by omega)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- the accessor layer on Gen's word buffer reads the J instruction's fields -/
theorem acc_at (C : List J) (hj : ∀ j ∈ C, JOK j) (hn : C.length < 2 ^ 50) {i : Nat} (hi : i < C.length) :
    _root_.C.e20 (C.map encG) C.length.toUInt64 i.toUInt64 = jk C[i] ∧ _root_.C.e21 (C.map encG) i.toUInt64 = jA C[i] ∧
    _root_.C.e22 (C.map encG) i.toUInt64 = jB C[i] ∧ _root_.C.e23 (C.map encG) i.toUInt64 = jC C[i] ∧
    _root_.C.e24 (C.map encG) i.toUInt64 = jop C[i] := by
  have hb := bget_enc C hi hn
  have hok := hj C[i] (List.getElem_mem hi)
  refine ⟨?_, JT.jArmBits.l2_A _ _ _ hb hok, JT.jArmBits.l2_B _ _ _ hb hok,
    JT.jArmBits.l2_C _ _ _ hb hok, JT.jArmBits.l2_op _ _ _ hb hok⟩
  unfold _root_.C.e20
  rw [ite_eq_left ((U64.toU_lt _ _ (by omega) (by omega)).2 hi)]
  show _root_.C.e25 (bget _ _) = _
  rw [hb]; exact JT.jArmBits.l2_kind _ hok

theorem e120_at (C : List J) (hj : ∀ j ∈ C, JOK j) (hn : C.length < 2 ^ 50) {i : Nat} (hi : i < C.length) :
    _root_.C.e120 (C.map encG) C.length.toUInt64 i.toUInt64 =
      _root_.C.e140 C.length.toUInt64 i.toUInt64 (jk C[i]) (jA C[i]) (jB C[i]) (jC C[i]) (jop C[i]) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := acc_at C hj hn hi
  unfold _root_.C.e120; rw [a1, a2, a3, a4, a5]

theorem e121_at (C : List J) (hj : ∀ j ∈ C, JOK j) (hn : C.length < 2 ^ 50) {i : Nat} (hi : i < C.length) (z o : Buf) :
    _root_.C.e121 (C.map encG) C.length.toUInt64 z o i.toUInt64 = o ++ xb z i C[i] := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := acc_at C hj hn hi
  unfold _root_.C.e121; rw [a1, a2, a3, a4, a5, e141_app]; rfl

/-- the offset table of `0..i` -/
def zpre (C : List J) (i : Nat) : Buf := (List.range (i + 1)).map fun p => (xoffs C p).toUInt64

theorem zpre_get (C : List J) {i : Nat} (hi : i < 2 ^ 50) : bget (zpre C i) i.toUInt64 = (xoffs C i).toUInt64 := by
  unfold bget zpre; rw [U64.toU_toNat _ (by omega)]
  simp [List.getD_eq_getElem?_getD]

theorem lenAt_eq (C : List J) {i : Nat} (hi : i < C.length) (z : Buf) : lenAt C i = (xb z i C[i]).length := by
  unfold lenAt; rw [List.getElem?_eq_getElem hi]; simp only
  have := xb_pos z i C[i]
  rw [show (xb [] i C[i]).length = (xb z i C[i]).length from e141_len_z _ _ _ _ _ _ _ _ _]; omega

theorem le_ite {c : Prop} [Decidable c] {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : (if c then a else b) ≤ n := by
  split <;> assumption

theorem xb_le (z : Buf) (i : Nat) (j : J) : (xb z i j).length ≤ 150 := by
  simp only [xb, _root_.C.e141, e103_len, e106_len, e107_len, e108_len, e109_len, e110_len, e111_len, e112_len,
    e113_len, e114_len, e116_len, e117_len, e130_len, e135_len, bpush, List.length_append, List.length_cons,
    List.length_nil, len_ite]
  repeat' apply le_ite
  all_goals omega

theorem xoffs_bound (C : List J) : ∀ i, xoffs C i ≤ 150 * i
  | 0 => Nat.le_refl _
  | i + 1 => by
    have ih := xoffs_bound C i
    have : lenAt C i ≤ 150 := by
      unfold lenAt; split
      · have := xb_le [] i (by assumption); omega
      · omega
    show xoffs C i + lenAt C i ≤ 150 * (i + 1); omega

theorem bsize_map (C : List J) : bsize (C.map encG) = C.length.toUInt64 := by simp [bsize]

theorem zpre_succ (C : List J) (i : Nat) (vl : UInt64) (hv : vl = (xoffs C (i + 1)).toUInt64) :
    bpush (zpre C i) vl = zpre C (i + 1) := by
  simp [zpre, bpush, hv, List.range_succ]

/-- **pass 1** -/
theorem pass1 (C : List J) (hj : ∀ j ∈ C, JOK j) (hn : C.length < 2 ^ 50) :
    ∀ (k i : Nat) (o : Buf), i ≤ C.length → C.length ≤ i + k → o.length = xoffs C i →
      _root_.C.e122 k (C.map encG) C.length.toUInt64 i.toUInt64 (zpre C i) o ≠ [] →
      (∀ m (_ : i ≤ m) (hm : m < C.length), xok C.length m C[m]) ∧ xoffs C C.length < 2 ^ 30 ∧
        _root_.C.e122 k (C.map encG) C.length.toUInt64 i.toUInt64 (zpre C i) o = ztab C
  | 0, i, o, _, _, _, h => absurd rfl h
  | k + 1, i, o, h1, h2, h3, h => by
    simp only [_root_.C.e122] at h ⊢
    by_cases hi : i < C.length
    · rw [ite_eq_left ((U64.toU_lt _ _ (by omega) (by omega)).2 hi)] at h ⊢
      by_cases z : (_root_.C.e120 (C.map encG) C.length.toUInt64 i.toUInt64 == 0) = true
      · rw [ite_eq_left z] at h; exact absurd rfl h
      · rw [ite_eq_right z] at h ⊢
        have hz : _root_.C.e120 (C.map encG) C.length.toUInt64 i.toUInt64 ≠ 0 := fun e => z (by rw [e]; rfl)
        rw [e121_at C hj hn hi] at h ⊢
        have hz' : zpre C i = zpre C i := rfl
        have hlen : (o ++ xb (zpre C i) i C[i]).length = xoffs C (i + 1) := by
          rw [List.length_append, h3, ← lenAt_eq C hi]; rfl
        have hb : bsize (o ++ xb (zpre C i) i C[i]) = (xoffs C (i + 1)).toUInt64 := by unfold bsize; rw [hlen]
        rw [hb, zpre_succ C i _ rfl, U64.toU_succ _ (by omega)] at h ⊢
        obtain ⟨r1, r2, r3⟩ := pass1 C hj hn k (i + 1) _ (by omega) (by omega) hlen h
        refine ⟨fun m hm1 hm2 => ?_, r2, r3⟩
        rcases Nat.lt_or_eq_of_le hm1 with hlt | rfl
        · exact r1 m (by omega) hm2
        · rw [e120_at C hj hn hi] at hz; exact hz
    · rw [ite_eq_right (fun q => hi ((U64.toU_lt _ _ (by omega) (by omega)).1 q))] at h ⊢
      have hie : i = C.length := by omega
      subst hie
      rw [zpre_get C hn] at h ⊢
      by_cases q : (xoffs C C.length).toUInt64 < 1073741824
      · rw [ite_eq_left q]
        have hb := xoffs_bound C C.length
        refine ⟨fun m h1 h2 => absurd h2 (by omega), ?_, rfl⟩
        rw [UInt64.lt_iff_toNat_lt, U64.toU_toNat _ (by omega)] at q; exact q
      · rw [ite_eq_right q] at h; exact absurd rfl h

theorem xblk_get (C : List J) {i : Nat} (hi : i < C.length) : xblk C i = xb (ztab C) i C[i] := by
  unfold xblk; rw [List.getElem?_eq_getElem hi]

/-- the blocks from J pc `i` -/
def xfrom (C : List J) (i : Nat) : Buf := (List.range' i (C.length - i)).flatMap (xblk C)

/-- **pass 2** -/
theorem pass2 (C : List J) (hj : ∀ j ∈ C, JOK j) (hn : C.length < 2 ^ 50) :
    ∀ (k i : Nat) (o : Buf), i ≤ C.length → C.length ≤ i + k →
      _root_.C.e123 k (C.map encG) C.length.toUInt64 (ztab C) i.toUInt64 o = o ++ xfrom C i
  | 0, i, o, h1, h2 => by
    have : i = C.length := by omega
    subst this; simp [_root_.C.e123, xfrom]
  | k + 1, i, o, h1, h2 => by
    simp only [_root_.C.e123]
    by_cases hi : i < C.length
    · rw [ite_eq_left ((U64.toU_lt _ _ (by omega) (by omega)).2 hi), e121_at C hj hn hi, U64.toU_succ _ (by omega),
        pass2 C hj hn k (i + 1) _ (by omega) (by omega)]
      unfold xfrom
      rw [show C.length - i = (C.length - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, xblk_get C hi]
      simp
    · rw [ite_eq_right (fun q => hi ((U64.toU_lt _ _ (by omega) (by omega)).1 q))]
      have : i = C.length := by omega
      subst this; simp [xfrom]

theorem xfrom_zero (C : List J) : xfrom C 0 = xcode C := by
  unfold xfrom xcode; rw [List.range_eq_range']; rfl

/-- **the translator's result is the image's code, for a well-formed program** -/
theorem e124_img (C : List J) (hj : ∀ j ∈ C, JOK j) (hn : C.length < 2 ^ 50) (h : _root_.C.e124 (C.map encG) ≠ []) :
    XWf C ∧ _root_.C.e124 (C.map encG) = xcode C := by
  unfold _root_.C.e124 at h ⊢
  simp only [bsize_map] at h ⊢
  by_cases a1 : (C.length.toUInt64 == 0) = true
  · rw [ite_eq_left a1] at h; exact absurd rfl h
  rw [ite_eq_right a1] at h ⊢
  by_cases a2 : (262144 : UInt64) < C.length.toUInt64
  · rw [ite_eq_left a2] at h; exact absurd rfl h
  rw [ite_eq_right a2] at h ⊢
  have hsm : C.length ≤ 262144 := by
    have : ¬ (262144 : Nat) < C.length := fun q => a2 ((U64.toU_lt _ _ (by decide) (by omega)).2 q)
    omega
  have hz0 : bpush bnew 0 = zpre C 0 := rfl
  rw [hz0] at h ⊢
  generalize hz : _root_.C.e122 16777216 (C.map encG) C.length.toUInt64 0 (zpre C 0) bnew = z at h ⊢
  by_cases a3 : (bsize z == 0) = true
  · rw [ite_eq_left a3] at h; exact absurd rfl h
  have hne : _root_.C.e122 16777216 (C.map encG) C.length.toUInt64 (0 : Nat).toUInt64 (zpre C 0) bnew ≠ [] := by
    intro e; apply a3; simp only [show (0 : Nat).toUInt64 = 0 from rfl] at e; rw [← hz, e]; rfl
  obtain ⟨r1, r2, r3⟩ := pass1 C hj hn 16777216 0 bnew (by omega) (by omega) rfl hne
  simp only [show (0 : Nat).toUInt64 = 0 from rfl] at r3
  rw [ite_eq_right a3, ← hz, r3]
  have hpos : 0 < C.length := by
    rcases Nat.eq_zero_or_pos C.length with e | e
    · exact absurd (by rw [e]; rfl) a1
    · exact e
  refine ⟨⟨hpos, hsm, fun i j hc => ?_, r2, hj⟩, ?_⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hc
    exact r1 i (Nat.zero_le _) hi
  · have := pass2 C hj hn 16777216 0 bnew (by omega) (by omega)
    simp only [show (0 : Nat).toUInt64 = 0 from rfl] at this
    rw [this, xfrom_zero]; rfl

end X86K
