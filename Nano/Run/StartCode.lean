/- Machine bridge (Opus box E): the code around the defs — the stubs (g34: word 0 = jump to the start code, the
out-of-memory and capacity exits) and the start code (g35 / GenTop.startW: heap and stack set-up, the call of main,
the copy of main's output buffer to a3, the exit registers) — as J templates, and the byte-store lemmas. -/
import Nano.Codegen.GenTop
import Nano.Run.ExprBridge
import Nano.Run.AllocCode
namespace CallProbe

theorem byte_get (x : UInt64) (k : Nat) (hk : k < 8) (y : UInt64) :
    ((((x &&& ~~~((255 : UInt64) <<< (8 * k).toUInt64)) ||| ((y &&& 255) <<< (8 * k).toUInt64)) >>> (8 * k).toUInt64) &&& 255)
      = y &&& 255 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, U64.getLsbD_255]
  have e : 8 * k % 64 = 8 * k := by omega
  rw [e]
  by_cases h : i < 8
  · simp [h, show 8 * k + i < 64 by omega, show ¬ 8 * k + i < 8 * k by omega]
  · simp [h]

theorem byte_other (x : UInt64) (k k' : Nat) (hk : k < 8) (hk' : k' < 8) (hne : k ≠ k') (y : UInt64) :
    ((((x &&& ~~~((255 : UInt64) <<< (8 * k).toUInt64)) ||| ((y &&& 255) <<< (8 * k).toUInt64)) >>> (8 * k').toUInt64) &&& 255)
      = (x >>> (8 * k').toUInt64) &&& 255 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, U64.getLsbD_255]
  have e : 8 * k % 64 = 8 * k := by omega
  have e' : 8 * k' % 64 = 8 * k' := by omega
  rw [e, e']
  by_cases h : i < 8
  · by_cases h2 : 8 * k' + i < 8 * k
    · simp [h, h2, show 8 * k' + i < 64 by omega]
    · have h3 : ¬ 8 * k' + i - 8 * k < 8 := by omega
      simp [h, h2, h3, show 8 * k' + i < 64 by omega]
  · simp [h]

/-- a byte store is read back -/
theorem lbm_sbm_same (m : Nat → UInt64) (a : Nat) (v : UInt64) : lbm (sbm m a v) a = v &&& 255 := by
  unfold lbm sbm; simp only [ite_true]
  exact byte_get _ (a % 8) (Nat.mod_lt _ (by decide)) v

/-- and leaves every other byte -/
theorem lbm_sbm_other (m : Nat → UInt64) (a a' : Nat) (v : UInt64) (h : a' ≠ a) : lbm (sbm m a v) a' = lbm m a' := by
  unfold lbm sbm
  by_cases hc : a' - a' % 8 = a - a % 8
  · rw [ite_eq_left hc, hc]
    exact byte_other _ (a % 8) (a' % 8) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) v
  · rw [ite_eq_right hc]

end CallProbe

namespace Templates
open CallProbe C GenRef

/-- a stop: status, length 0, back to the caller -/
def exitT (imm : Int) : List J := [.addi 10 0 imm, .addi 11 0 0, .ld 1 12 0, .ld 8 12 8, .jalr 0 1]

/-- the start code at word S (main at word w): the word below the top of the work block (x31 + 8 after main) holds the length of the output block; set-up, call; an output that
does not fit: to the stop with status −34 behind the end; else copy loop, exit -/
def startJ (S w : Nat) : List J :=
  [.addi 30 12 240, .srli 31 2 3, .slli 31 31 3, .addi 31 31 (-8), .bgeu 31 30 4, .addi 10 0 (-12), .addi 11 0 0, .jalr 0 1,
   .sd 14 31 0, .sd 1 12 0, .sd 8 12 8, .addi 28 10 0, .addi 29 11 0, .jal 1 (((100 : Nat) : Int) - ((S + 13 : Nat) : Int)),
   .jal 1 ((w : Int) - ((S + 14 : Nat) : Int)),
   .ld 5 31 0, .ld 7 5 0, .ld 30 31 8, .bgeu 30 7 2, .jal 0 19,
   .bne 7 0 4, .addi 10 0 0, .addi 11 0 0, .jal 0 12,
   .addi 11 7 0, .addi 6 5 16, .addi 14 13 0,
   .beq 7 0 7, .ld 15 6 0, .sb 15 14 0, .addi 6 6 8, .addi 14 14 1, .addi 7 7 (-1), .jal 0 (-6),
   .addi 10 0 0, .ld 1 12 0, .ld 8 12 8, .jalr 0 1] ++ exitT (-34)

/-- the words 1 .. of every program: the two exits, `giveT` at word 11, `headT` and `takeT` at word 25, `growT` at word 53, `initT` at word 100 -/
def stubT : List J :=
  [.addi 10 0 (-12), .addi 11 0 0, .ld 1 12 0, .ld 8 12 8, .jalr 0 1, .addi 10 0 (-105), .addi 11 0 0, .ld 1 12 0, .ld 8 12 8, .jalr 0 1] ++
  giveT ++ headT ++ takeT 1 29 ++ growT 53 ++ initT

/-- the stubs (word 0 = the jump to the start code at word S) -/
def stubJ (S : Nat) : List J := .jal 0 (S : Int) :: stubT

theorem takeT_len : (takeT 1 29).length = 24 := by decide +kernel
theorem growT_len : (growT 53).length = 47 := by decide +kernel

theorem stub_routines {C : List J} {S : Nat} (h : At C 0 (stubJ S)) : Routines C := by
  have h' : At C 0 (([.jal 0 (S : Int), .addi 10 0 (-12), .addi 11 0 0, .ld 1 12 0, .ld 8 12 8, .jalr 0 1, .addi 10 0 (-105), .addi 11 0 0, .ld 1 12 0,
    .ld 8 12 8, .jalr 0 1] ++ giveT) ++ headT ++ takeT 1 29 ++ growT 53 ++ initT) := h
  exact ⟨by simpa using h'.left.left.left.left.right, by simpa [giveT, sizeT, headT] using h'.left.left.left.right, by simpa [giveT, headT, sizeT] using h'.left.left.right,
    by simpa [giveT, headT, sizeT, takeT_len] using h'.left.right, by simpa [giveT, headT, sizeT, takeT_len, growT_len] using h'.right⟩

/-- the word of the first def -/
def stubN : Nat := 109

theorem stubJ_len (S : Nat) : (stubJ S).length = stubN := by
  have : stubT.length = 108 := by decide +kernel
  rw [stubJ, List.length_cons, this]; rfl

theorem startJ_len (S w : Nat) : (startJ S w).length = 43 := rfl

/-- every Gen jump word is a J jal (no range condition at the word level) -/
theorem g13_any (rd a b : UInt64) : g13 rd a b = encG (.jal rd.toNat ((b.toNat : Int) - (a.toNat : Int))) := by
  unfold g13; simp only [encG]
  rw [Fixup.off_eq, iu_ofInt]; simp [Nat.toUInt64]

theorem stH_exact (o : Buf) (ho : o.length + 43 < 2 ^ 32) : stH o = o ++ ((startJ o.length 0).take 14).map encG := by
  have i0 : iu 0 = 0 := by decide
  have i16 : iu 16 = 16 := by decide
  have i24 : iu 240 = 240 := by decide
  have im : iu (-1) = g_901 := by decide
  have im12 : iu (-12) = g_912 := by decide
  have im8 : iu (-8) = g_908 := by decide
  have i8 : iu 8 = 8 := by decide
  have i44 : iu (4 * 4) = 16 := by decide
  have e : (bsize (o ++ [g10 30 12 240, g2 g_19 5 31 2 3, g2 g_19 1 31 31 3, g10 31 31 g_908, g4 7 31 30 16, g10 10 0 g_912, g10 11 0 0, g2 g_103 0 0 1 0, g12 14 31 0, g12 1 12 0, g12 8 12 8, g10 28 10 0,
      g10 29 11 0])).toNat = o.length + 13 := by simp [bsize]; omega
  simp only [stH, g83, bpush, List.append_assoc, List.cons_append, List.nil_append, g13_any, e]
  simp [startJ, exitT, encG, i0, i16, i24, im12, im8, i8]

theorem startW_exact (o : Buf) (w : UInt64) (ho : o.length + 43 < 2 ^ 32) :
    startW o w = o ++ (startJ o.length w.toNat).map encG := by
  have i0 : iu 0 = 0 := by decide
  have i16 : iu 16 = 16 := by decide
  have i24 : iu 240 = 240 := by decide
  have im : iu (-1) = g_901 := by decide
  have im12 : iu (-12) = g_912 := by decide
  have im8 : iu (-8) = g_908 := by decide
  have i8 : iu 8 = 8 := by decide
  have i44 : iu (4 * 4) = 16 := by decide
  have i47 : iu (4 * 7) = 28 := by decide
  have i1 : iu 1 = 1 := by decide
  unfold startW stT
  rw [stH_exact _ ho]
  simp only [g83, bpush, bsize, g13_any]
  have i28 : iu 28 = 28 := by decide
  have im3 : iu (-34) = g_934 := by decide
  have e33 : (UInt64.ofNat o.length + 33).toNat = o.length + 33 := by
    rw [UInt64.toNat_add]; simp; omega
  have e27 : (UInt64.ofNat o.length + 33 - 6).toNat = o.length + 27 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e33]; simp), e33]; simp
  simp [startJ, exitT, encG, i0, i16, i24, im, im8, im3, i8, i1, i28, Nat.toUInt64, e27]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 2 <;> omega

theorem g34_words : g34 bnew g_999 = 0 :: stubT.map encG := by decide +kernel

theorem g34_len : (g34 bnew g_999).length = stubN := by
  have := stubJ_len 0; rw [g34_words]; simpa [stubJ] using this

theorem stubs_exact (r : Buf) (hr : r.length + stubN < 2 ^ 32) :
    bset (g34 bnew g_999 ++ r) 0 (g13 0 0 (bsize (g34 bnew g_999 ++ r))) = (stubJ (stubN + r.length)).map encG ++ r := by
  have hl : (bsize (g34 bnew g_999 ++ r)).toNat = stubN + r.length := by
    simp only [bsize, List.length_append, g34_len]; simp; omega
  rw [g13_any, hl, g34_words]; simp [bset, stubJ]

end Templates
