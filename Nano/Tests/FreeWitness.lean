/- Nano/Tests/FreeWitness: **one program that really frees**, through every stage: `let b := bpush bnew (rd x 0); put [] (bget b 0 + 1)`.  The ownership stage writes
`free b` behind the last use (`p5'`); that program is what Gen gets (`gOf5`), and it gives the value of the text, which knows no `free` (`sem5'`, `cert5`).  The run on the
RISC-V model: Nano/Tests/AuditWitness (`free_applies`). -/
import Nano.Tests.MainCert
import Nano.Tests.MainWitness
import Nano.Main.ParCapBnd
namespace NanoMain.FreeWitness
open ParSpec Templates

def x5 : List UInt8 := "def m (x : List UInt8) : List UInt8 := let b := bpush bnew (rd x 0); put [] (bget b 0 + 1)".toUTF8.toList
def m5 (x : List UInt8) : List UInt8 := put [] (rd x 0 + 1)
/-- the parser's program: slot 0 holds the list b -/
def p5 : List DefA := [⟨0, 0, 1, 0, 1, .letE 0 1 (.prim 9 [.prim 5 [], .prim 2 [.const 0]]) (.prim 4 [.prim 5 [], .bin 1 (.prim 7 [.loc 0 1, .const 0]) (.const 1)])⟩]
/-- what the stage writes: `let b := ..; let r := put ..; let z := free b; r` -/
def p5' : List DefA := [⟨0, 0, 3, 0, 1, .letE 0 1 (.prim 9 [.prim 5 [], .prim 2 [.const 0]])
  (.letE 2 1 (.prim 4 [.prim 5 [], .bin 1 (.prim 7 [.loc 0 1, .const 0]) (.const 1)]) (.letE 1 1 (.prim 10 [.loc 0 1]) (.loc 2 1)))⟩]

theorem hp5 : ParsesProgram (C.s10 x5) p5 := progEq_eq (by decide +kernel)
theorem hn5 : NumSpec.numOkP p5 = true := by decide +kernel
theorem hl5 : DsSpec.LexesD x5 (C.s10 x5) := ⟨_, LexSpec.s10_sound x5 (by decide +kernel) _ rfl (by decide +kernel), by decide +kernel⟩
/-- **the stage writes the free** -/
theorem o5 : C.o41 (serialize p5) = serialize p5' := by decide +kernel
theorem g5 : C.g41 x5 (serialize p5') ≠ [] := by
  intro e; have h : (C.g41 x5 (serialize p5')).isEmpty = false := by decide +kernel
  rw [e] at h; cases h
/-- the compiler accepts the text, if the parser run is as the parser's specification says (natively checked, see MainWitness) -/
theorem acc5 (hy : C.y16 (C.t10 (C.s10 x5)) = serialize p5) : mC x5 = C.g41 x5 (serialize p5') ∧ mC x5 ≠ [] := by
  have hlay : (C.l10 x5 == 1) = true := by decide +kernel
  have hu : C.u10 (serialize p5) = serialize p5 := by decide +kernel
  have e : mC x5 = C.g41 x5 (serialize p5') := by simp only [mC, hlay, ite_true, hy, hu, o5]
  exact ⟨e, e ▸ g5⟩

theorem stage5 : StageOut p5 p5' := by
  have hts : (C.s10 x5).length < 2 ^ 24 := by decide +kernel
  obtain ⟨hb, hDB⟩ := parsed_bnd hp5 hts
  refine stage_eq hp5 hb hDB (ParSerLen.ser_lt hp5 hts) o5 fun d hd => ?_
  have wa : ∀ {e : Nd}, Hd e → (∀ c ∈ NumP.kids e, WA c) → WA e := .mk
  obtain rfl : d = p5'.head (by decide) := by simpa [p5'] using hd
  refine ⟨by simp only [p5', List.head_cons, DB, NB, NBL]; decide, ?_⟩
  simp only [p5', List.head_cons]
  repeat' first
    | exact fun _ h => absurd h List.not_mem_nil
    | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
    | refine wa (by simp only [Hd] <;> decide) ?_
theorem pOf5 : pOf x5 = some p5 := pOf_eq hl5 hp5 hn5
theorem gOf5 : gOf x5 = some p5' := by unfold gOf; rw [pOf5]; exact gP_eq o5 stage5

/-- the value of the program without frees .. -/
theorem sem5 (inp : List UInt8) : Sem κC p5 inp = .ok (m5 inp) := rfl
/-- .. is that of the program with its free -/
theorem sem5' (inp : List UInt8) : SemF κC p5' inp = .ok (m5 inp) := (stage5.sem κC inp _).2 (sem5 inp)
theorem cert5 (inp : List UInt8) : srcRun ⟨x5⟩ inp = some (m5 inp) := by simp [srcRun, pOf5, sem5 inp, Except.toOption]
end NanoMain.FreeWitness
