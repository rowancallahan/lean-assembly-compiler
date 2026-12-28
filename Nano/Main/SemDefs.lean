/- Nano/Main/SemDefs: the definitions of the machine-independent half of the end-to-end statement, without the lexer facts:
the driver `mC`, the stage hypotheses `ParStage`/`LinearK`/`BndP`/`OwnStage`/`BndStage`, and the driver facts.
Split from Nano/Main/Sem.lean (Testing/notes/BUILD_SPEED.md): the modules that only mention `mC` or a stage hypothesis
import this file and so do not rebuild when a lexer proof (Nano/Lexer/Lex2Sound.lean) changes.-/
import Nano.Lexer.Lex2
import Nano.Lexer.Lay
import Nano.Parser.Par1
import Nano.Lexer.Typ
import Nano.Codegen.Gen
import Nano.Ownership.Own
import Nano.Ownership.OwnSpec
import Nano.Parser.ParInv
import Nano.Lexer.ParTokWF
import Nano.Parser.NumC

namespace NanoMain
open ParSpec

/-- C's driver, the same expression as `m` in `Testing/nano/v2self/build_self_S.py`:
the layout check `l10` (Nano/Lexer/Lay.lean, `= LaySpec.layOk`), then the front end and Gen -/
def mC (x : List UInt8) : List UInt8 :=
  if C.l10 x == 1 then C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []

/-- an accepted text passed the layout check, and `mC` is the front end and Gen on it -/
theorem mC_ne {x : List UInt8} (h : mC x ≠ []) :
    C.l10 x = 1 ∧ mC x = C.g41 x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) := by
  unfold mC at *
  by_cases e : (C.l10 x == 1) = true
  · rw [ite_eq_left e] at *; exact ⟨beq_iff_eq.1 e, rfl⟩
  · rw [ite_eq_right e] at h; exact absurd rfl h


/-! ## the stage hypotheses -/

/-- the parser: `ParInv.ParserSound` for well-formed token streams below 2^24 words (proved: `ParInv.parserSound`) -/
def ParStage : Prop := ∀ ts : List UInt64, ParSpec.TokWF ts → ts.length < 2 ^ 24 → ParInv.ParserSound ts

/-- the ownership discipline (`OwnSpec.progOk`) with slot kinds 0 (word) / 1 (owned) / 2 (read-only) -/
def LinearK (p : List DefA) : Prop := ∃ Ks, OwnSpec.progOk [] [] Ks p = true ∧ ∀ K ∈ Ks, ∀ k ∈ K, k ≤ 2

/-- size bounds the ownership stage needs (= `OwnWF.Bnd`): `serialize` writes numbers mod 2^64 -/
def BndP (p : List DefA) : Prop := p.length < 2 ^ 64 ∧ ∀ d ∈ p, d.nslots < 2 ^ 20 ∧ d.nres < 2 ^ 64

/-- the ownership stage (proved: `OwnP.own_stage`): on a parsed program within `BndP` whose serialization is below 2^64
words, a non-empty result of `o41` certifies `LinearK` -/
def OwnStage : Prop := ∀ (ts : List UInt64) (p : List DefA), ParsesProgram ts p → BndP p → (serialize p).length < 2 ^ 64 →
  C.o41 (serialize p) ≠ [] → LinearK p

/-- the size bounds `BndP` (proved from the parser's width cap `nx + w < 2^20`: `bndStage`, Nano/Main/ParCapBnd.lean) -/
def BndStage : Prop := ∀ (c : List UInt8) (ts : List UInt64) (p : List DefA), ParsesProgram ts p → ts.length < 2 ^ 24 →
  C.g41 c (serialize p) ≠ [] → BndP p

/-! ## facts used by the composition -/

/-- `o41` returns its input or nothing -/
theorem o41_ne (x : Buf) (h : C.o41 x ≠ []) : C.o41 x = x := by
  have key : ∀ r : UInt64, (if (r == 1) = true then x else bnew) ≠ [] → (if (r == 1) = true then x else bnew) = x := by
    intro r hr
    by_cases hc : (r == 1) = true
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc] at hr; exact absurd rfl hr
  exact key _ h

/-- `u10` returns its input or nothing -/
theorem u10_ne (x : Buf) (h : C.u10 x ≠ []) : C.u10 x = x := by
  unfold C.u10 at *
  generalize C.u11 x = V at h ⊢
  obtain ⟨ok, b⟩ := V
  dsimp only at h ⊢
  by_cases hc : (ok == 1) = true
  · by_cases h2 : (C.u127 x == 1) = true
    · rw [ite_eq_left hc, ite_eq_left h2]
    · rw [ite_eq_left hc, ite_eq_right h2] at h; exact absurd rfl h
  · rw [ite_eq_right hc] at h; exact absurd rfl h

theorem g41_nil (c : List UInt8) : C.g41 c [] = [] := by
  simp [C.g41, C.g42, bget]

theorem refParse_nil : refParse [] = none := by decide

end NanoMain
