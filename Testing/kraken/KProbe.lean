/- Phase-1 feasibility probe (Testing/notes/ARM_KRAKEN_PLAN.md): one nano AArch64 form, `add xd, xn, #i`
(`Nano/Run/ArmEnc.lean`'s `addi`, the most frequent ALU word of GA_arm.bin), end to end on Kraken's AArch64 semantics
(github.com/AeneasVerif/kraken @ 120924f9, MIT; used unmodified, not copied):
* `dec`: the decoder fragment a Kraken machine needs (32-bit word ↦ Kraken `Instr`), here for this one form;
* `dec_addi`: it decodes nano's encoding with SYMBOLIC register and immediate fields (omega, no `decide`);
* `step_addi`: Kraken's own `Instr.interp`, resolved deterministically by `run1`, gives the A64Sem `addi` result.
Not part of any build target of the repo; build: `cd Testing/kraken && lake build`. -/
import Kraken.AArch64.OmniSemantics

namespace KProbe

/-- the general-purpose register `x<d>` (d < 31; anything else ↦ x30, never used: `dec` checks d < 31) -/
def xr (d : Nat) : XReg :=
  match d with
  | 0 => .X0 | 1 => .X1 | 2 => .X2 | 3 => .X3 | 4 => .X4 | 5 => .X5 | 6 => .X6 | 7 => .X7
  | 8 => .X8 | 9 => .X9 | 10 => .X10 | 11 => .X11 | 12 => .X12 | 13 => .X13 | 14 => .X14 | 15 => .X15
  | 16 => .X16 | 17 => .X17 | 18 => .X18 | 19 => .X19 | 20 => .X20 | 21 => .X21 | 22 => .X22 | 23 => .X23
  | 24 => .X24 | 25 => .X25 | 26 => .X26 | 27 => .X27 | 28 => .X28 | 29 => .X29 | _ => .X30

/-- nano's encoding of `add xd, xn, #i` (verbatim `ArmEnc.addi`, Nano/Run/ArmEnc.lean) -/
def addi (d n i : Nat) : Nat := 0x91000000 + i * 2 ^ 10 + n * 2 ^ 5 + d

/-- the Kraken instruction `add xd, xn, #i` -/
def addiK (d n i : Nat) : Instr :=
  ⟨.W64, .ADD_e (.low (.reg (xr d)) .W64) (.low (.reg (xr n)) .W64) (.imm ⟨.int64 (Int64.ofNat i), .S0⟩)⟩

/-- decoder fragment: `add (immediate), 64-bit, no shift` with d, n < 31; every other word: none -/
def dec (w : Nat) : Option Instr :=
  if (w / 2 ^ 22 = 0x244) ∧ (w % 32 < 31) ∧ (w / 32 % 32 < 31) then
    some (addiK (w % 32) (w / 32 % 32) (w / 1024 % 4096))
  else none

theorem dec_addi (d n i : Nat) (hd : d < 31) (hn : n < 31) (hi : i < 4096) :
    dec (addi d n i) = some (addiK d n i) := by
  have h1 : addi d n i / 2 ^ 22 = 0x244 := by unfold addi; omega
  have h2 : addi d n i % 32 = d := by unfold addi; omega
  have h3 : addi d n i / 32 % 32 = n := by unfold addi; omega
  have h4 : addi d n i / 1024 % 4096 = i := by unfold addi; omega
  simp only [dec, h1, h2, h3, h4, hd, hn, and_self, ite_true]

/-- one Kraken effect, resolved deterministically: Kraken models no access permissions (the `require_*` effects
pass); a load or store outside the mapped memory, an unimplemented or nondeterministic step, an unaligned sp: no step -/
def resolve : Effects → Option MachineState
  | .done a => some a
  | .require_read_access _ _ ok => resolve (ok ())
  | .require_write_access _ _ ok => resolve (ok ())
  | .require_exec_access _ ok => resolve (ok ())
  | _ => none

/-- no labels: nano's words branch by pc-relative offsets (`ConstExpr.int64`, `evalBranchTarget`) -/
@[instance_reducible] def noLabels : Labels := ⟨fun _ => none⟩

/-- one instruction at `s.pc` (4 bytes), as Kraken's `Directives.interp` runs a one-directive list -/
def run1 (i : Instr) (s : MachineState) : Option MachineState :=
  letI := noLabels
  resolve (i.interp s.data ⟨s.pc, s.pc + 4⟩ (fun d => .done ⟨d, s.pc + 4⟩) (fun a d => .done ⟨d, a⟩))

/-- **`add xd, xn, #i` on Kraken**: x[d] := x[n] + i, pc + 4, nothing else changes -/
theorem step_addi (s : MachineState) (d n i : Nat) (hi : i < 4096) :
    run1 (addiK d n i) s =
      some ⟨{ s.data with regs := s.data.regs.setXReg (xr d) ((s.data.regs.getXReg (xr n)).toBitVec + BitVec.ofNat 64 i) },
        s.pc + 4⟩ := by
  have hi' : (Int64.ofNat i).toInt = (i : Int) := by
    rw [Int64.toInt_ofNat_of_lt (by omega)]
  simp [run1, addiK, resolve, Instr.interp, Operation.interp, ExtOrImmReg.interp, ConstExpr.interp!,
    MachineData.setRegOrSp, Reg64s.setRegOrSp, Reg64s.getRegOrSp, Reg64s.getRegOrSp64, Reg64s.setRegOrSp64,
    RegOrSp.base, BitVec.take, hi']

/-- the decoded word steps as nano's A64Sem `addi` field says (register view only) -/
theorem word_addi (s : MachineState) (d n i : Nat) (hd : d < 31) (hn : n < 31) (hi : i < 4096) :
    ((dec (addi d n i)).bind fun k => run1 k s) =
      some ⟨{ s.data with regs := s.data.regs.setXReg (xr d) ((s.data.regs.getXReg (xr n)).toBitVec + BitVec.ofNat 64 i) },
        s.pc + 4⟩ := by
  rw [dec_addi d n i hd hn hi, Option.bind_some, step_addi s d n i hi]

end KProbe

#print axioms KProbe.word_addi
