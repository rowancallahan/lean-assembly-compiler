/- **C compiled by itself, for C's actual source text.**  `SrcGen.X0` is the byte list of
`Testing/nano/v2self/self_S_input.txt`: it is written as the concatenation of the per-def chunks of that file, and the
generator `Testing/nano/v2self/srclink/gen.lean` reads the file with `IO.FS.readBinFile` and refuses to write the
modules unless the chunks concatenate to exactly those bytes (`cut does not cover the text`).  The kernel-checked
`SrcGen.link_pc` says X0 lexes and parses to the certified AST `Cert.PC.all`; the certificate `Cert.sem_C` says that
AST means `mC`; `C_correctLO` says compiled code runs as the meaning.  No hypotheses remain except, in `self_correct_C`,
the ones every `CompileCorrect` statement has: `compileC ⟨X0⟩ = some compiled` (holds iff `mC X0 ≠ []`; the
bootstrap fixpoint shows it empirically, a proof needs kernel evaluation of `mC` on the 66 KB text), a correct start,
and enough output and work space. -/
import Nano.Main.SelfLink
import Nano.SelfHost.SrcLink.Top
open LeanRV64D
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec

set_option maxRecDepth 200000 in
/-- C's own text has no `match` (checked by the kernel on its token list) -/
theorem noMatch_C : DsSpec.matchTok ∉ SrcGen.T0 := by decide +kernel

set_option maxRecDepth 200000 in
/-- C's own text has no `let x := []` (checked by the kernel on its token words) -/
theorem noNil_C : DsSpec.noNilLet (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- C's own loops have their zero clause first (checked by the kernel on its token words) -/
theorem noSwap_C : DsSpec.noSwap (SrcGen.W0.length + 1) SrcGen.W0 false = true := by decide +kernel

set_option maxRecDepth 200000 in
/-- C's own text has no `_` (checked by the kernel on its token words) -/
theorem noWild_C : DsSpec.noWild (SrcGen.W0.length + 1) SrcGen.W0 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem len_C : SrcGen.W0.length < 2 ^ 24 := by decide +kernel

/-- a list check in two parts (the kernel evaluates `numOkP` of C in parts of 64 defs: one evaluation needs too much memory) -/
private theorem all_split {α : Type} (n : Nat) (l : List α) (f : α → Bool) (h1 : (l.take n).all f = true)
    (h2 : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

/-- `numOkD` in C's own program -/
private def nk : ParSpec.DefA → Bool := NumSpec.numOkD (Cert.PC.all.map (·.kind)) (Cert.PC.all.map (·.nres))
set_option maxRecDepth 200000 in
private theorem nk0 : ((Cert.PC.all).take 64).all nk = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem nk1 : ((List.drop 64 (Cert.PC.all)).take 64).all nk = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem nk2 : ((List.drop 64 (List.drop 64 (Cert.PC.all))).take 64).all nk = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem nk3 : ((List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))).take 64).all nk = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem nk4 : ((List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all))))).take 64).all nk = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem nk5 : ((List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))))).take 64).all nk = true := by decide +kernel
set_option maxRecDepth 200000 in
private theorem nk6 : (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all))))))).all nk = true := by decide +kernel

/-- C's numerals mean what Lean's mean (NumSpec, checked by the kernel on its AST) -/
theorem num_C : NumSpec.numOkP Cert.PC.all = true :=
  all_split 64 (Cert.PC.all) nk nk0 (all_split 64 (List.drop 64 (Cert.PC.all)) nk nk1 (all_split 64 (List.drop 64 (List.drop 64 (Cert.PC.all))) nk nk2 (all_split 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))) nk nk3 (all_split 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all))))) nk nk4 (all_split 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 (Cert.PC.all)))))) nk nk5 nk6)))))

set_option maxRecDepth 200000 in
/-- no def of C is named like a root name of Lean (NameSpec; the kernel checks on its token words that every def name
is one character or has a digit or `_` second, `NameSpec.short`, which no root name is) -/
theorem names_C : NameSpec.namesOk SrcGen.W0 = true := NameSpec.namesOk_short (by decide +kernel)

set_option maxRecDepth 200000 in
/-- C's own text has a `;` for every `let` (checked by the kernel on its token words) -/
theorem bal_C : LexSpec.bal SrcGen.W0 = true := by decide +kernel

/-- C's text means its certified AST: it lexes, its words desugar to themselves (no `match`), and they parse -/
theorem hsrc_C : ∃ ts, DsSpec.LexesD SrcGen.X0 ts ∧ ParsesProgram ts Cert.PC.all ∧ NumSpec.numOkP Cert.PC.all := by
  obtain ⟨hl, hp⟩ := SrcGen.link_pc
  have ht := tokL_of_tokens (lexes_tokWF hl) SrcGen.tk0
  exact ⟨_, ⟨_, LexSpec.lexesN_bal hl bal_C, DsSpec.ds_id ht noMatch_C len_C noNil_C noSwap_C noWild_C names_C⟩, hp, num_C⟩

/-- **C's text means `mC`**: for every input shorter than 2^64 bytes, the meaning of C's source text is `mC inp`,
except on inputs where the meaning hits Gen's buffer capacity (2^19 words): there, and only there, it has no result. -/
theorem self_meaning_C (inp : List UInt8) (hin : inp.length < 2 ^ 64) :
    (Sem κC Cert.PC.all inp = .error .cap ∧ srcRun ⟨SrcGen.X0⟩ inp = none) ∨
    (Sem κC Cert.PC.all inp = .ok (mC inp) ∧ srcRun ⟨SrcGen.X0⟩ inp = some (mC inp)) :=
  self_meaning _ hsrc_C inp hin

/-- C's text computes `mC` on `SelfIn`: inputs shorter than 2^64 bytes on which the meaning does NOT hit the 2^19-word
capacity (inputs that hit it are excluded: there the source program has no result to compare against). -/
theorem self_computes_C : Computes (⟨SrcGen.X0⟩ : SrcC) (fun a : SelfIn => mC a.1) Subtype.val id :=
  self_computes _ hsrc_C

/-- **The code C emits for its own source text computes C.**  If C, run on its own source text `X0`, emits `compiled`,
then for every input `a` that does not hit the 2^19-word capacity, the emitted RISC-V code, started per the calling
convention with room for the output and at least `memoryNeeded` work bytes, returns to the caller with `mC a` in the
output block, its length in the length register, memory outside the output and work blocks and the callee-saved
registers unchanged, the machine still configured, and halted (it takes no step at the finish: the return address holds no loaded byte, `StartCorrect.returnAbsent`). -/
theorem self_correct_C (compiled : CompiledA) (a : SelfIn) (startState : riscv.State) (call : Call)
    (compiles : compileC ⟨SrcGen.X0⟩ = some compiled)
    (startsRight : StartCorrect riscv startState call compiled.code a.1)
    (outputFits : (mC a.1).length ≤ call.outputLength)
    (enough : memoryNeeded compiled a.1 ≤ call.workLength) :
    ∃ finishState, Runs riscv startState finishState ∧
      (riscv.observe finishState).programCounter = call.returnAddress ∧
      (riscv.observe finishState).register riscv.mapping.status ≠ oomFlag ∧
      readMemory (riscv.observe finishState) call.outputAddress (mC a.1).length = some (mC a.1) ∧
      (riscv.observe finishState).register riscv.mapping.outputLength = (mC a.1).length.toUInt64 ∧
      (∀ address, Outside address (call.outputAddress, (mC a.1).length) →
        Outside address (call.workAddress, call.workLength) →
        (riscv.observe finishState).memory address = (riscv.observe startState).memory address) ∧
      KeptRegisters riscv startState finishState ∧ riscv.configured finishState ∧
      Halted riscv finishState :=
  self_correct _ hsrc_C compiled a startState call compiles startsRight outputFits enough

end NanoMain
