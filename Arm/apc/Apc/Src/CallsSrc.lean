import Nano.Base.Compiler.CLang
import Nano.Base.Compiler.Frame
import Spec.Encode
namespace Proven.Mach.Riscv
theorem le8_byte (w : BitVec 64) (j : Nat) :
    w.extractLsb' (8 * j) 8 = (UInt8.ofNat (w.toNat / 256 ^ j % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  show _ = (UInt8.ofNat (w.toNat / 256 ^ j % 256)).toNat
  rw [UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide), BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul]

/-- the bytes of a word are its spec encoding -/
theorem le8_enc (w : BitVec 64) : le8 w = (Bytes.enc w).map (·.toBitVec) := by
  show _ = (leN 8 w.toNat).map (·.toBitVec)
  simp only [le8, List.range, List.range.loop, List.map, leN, le8_byte]
  simp [Nat.div_div_eq_div_mul]

theorem uncons {α : Type} {l : List α} {n : Nat} (h : l.length = n + 1) : ∃ a t, l = a :: t ∧ t.length = n := by
  cases l with
  | nil => exact absurd h (by simp)
  | cons a t => exact ⟨a, t, rfl, by simpa using h⟩

/-- any 8 bytes are the bytes of a word -/
theorem exists_le8 (l0 : List (BitVec 8)) (h0 : l0.length = 8) : ∃ w : BitVec 64, le8 w = l0 := by
  obtain ⟨b0, l1, rfl, h1⟩ := uncons h0
  obtain ⟨b1, l2, rfl, h2⟩ := uncons h1
  obtain ⟨b2, l3, rfl, h3⟩ := uncons h2
  obtain ⟨b3, l4, rfl, h4⟩ := uncons h3
  obtain ⟨b4, l5, rfl, h5⟩ := uncons h4
  obtain ⟨b5, l6, rfl, h6⟩ := uncons h5
  obtain ⟨b6, l7, rfl, h7⟩ := uncons h6
  obtain ⟨b7, l8, rfl, h8⟩ := uncons h7
  obtain rfl := List.eq_nil_of_length_eq_zero h8
  refine ⟨BitVec.ofNat 64 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat +
    256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))), ?_⟩
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  simp only [le8, List.range, List.range.loop, List.map]
  refine congr (congrArg _ ?_) (congr (congrArg _ ?_) (congr (congrArg _ ?_) (congr (congrArg _ ?_)
    (congr (congrArg _ ?_) (congr (congrArg _ ?_) (congr (congrArg _ ?_) (congr (congrArg _ ?_) rfl))))))) <;>
  (apply BitVec.eq_of_toNat_eq
   simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
   omega)

/-- the source-level specification of a program: on input `x` (with `pre x`) the entry call runs within
`need |x|` bytes of stack and leaves `f x` in the output word -/
def Computes (P : Prog) (main : Nat) (f : List UInt8 → BitVec 64) (pre : List UInt8 → Prop) (need : Nat → Nat) :
    Prop :=
  ∀ (x : List UInt8) (env : BEnv) (w0 : BitVec 64), pre x → env 1 = BitVec.ofNat 64 x.length →
    ∃ σ', CExec P (need x.length) (.call 4 main []) ⟨env, [x.map (·.toBitVec)], [[w0]]⟩ σ' ∧ σ'.wheap = [[f x]]

end Proven.Mach.Riscv
