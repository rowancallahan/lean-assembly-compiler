/- C as a compiler, machine-independent: source texts `SrcC` and their meaning `srcRun`
(lex, parse, `Sem κC`), the explicit work bound `spaceC` (`max 16 ∘ Msp`), `compileC` (C's driver `mC`), and
`compiler_correctG` (lexer, parser and ownership stages: an accepted text's code is Gen's code for a parsed linear
program). -/
import Nano.Parser.MainTyP
import Nano.Parser.ParInvRun
import Nano.Ownership.OwnStage
import Nano.Base.Compiler.AllocSpec
import Nano.Run.RunsDef
import Nano.Lexer.DsTop
import Nano.Lexer.OpSound
import Nano.Parser.NumSound
import Nano.Lexer.NlSound
import Nano.Main.Sem
import Nano.Parser.ParSerLen
namespace NanoMain
open Proven.Top Proven.Top.Alloc ParSpec

theorem lexes_det : ∀ {x : List UInt8} {t t' : List UInt64}, LexSpec.Lexes x t → LexSpec.Lexes x t' → t = t'
  | _, _, _, .nil, h => by
    cases h with
    | nil => rfl
    | cons hs _ => simp [LexSpec.step] at hs
  | _, _, _, .cons hs h1, h => by
    cases h with
    | nil => simp [LexSpec.step] at hs
    | cons hs' h2 =>
      rw [hs] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
      rw [lexes_det h1 h2]

theorem lexesS_det {n : Nat} {s : List Nat} {x : List UInt8} {t t' : List UInt64}
    (h : LexSpec.LexesS n s x t) (h' : LexSpec.LexesS n s x t') : t = t' := by
  induction h generalizing t' with
  | nil =>
    cases h' with
    | nil => rfl
    | cons _ hs _ => simp [LexSpec.step] at hs
  | site e _ ih =>
    cases h' with
    | site _ h2 => rw [ih h2]
    | cons ns _ _ => exact absurd e (ns _ rfl)
  | cons ns hs _ ih =>
    cases h' with
    | nil => simp [LexSpec.step] at hs
    | site e _ => exact absurd e (ns _ rfl)
    | cons _ hs' h2 =>
      rw [hs] at hs'; simp only [Option.some.injEq, Prod.mk.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
      rw [ih h2]

theorem lexesN_det {x : List UInt8} {t t' : List UInt64} (h : LexSpec.LexesN x t) (h' : LexSpec.LexesN x t') : t = t' := by
  obtain ⟨a, ha, h1⟩ := h
  obtain ⟨b, hb, h2⟩ := h'
  rw [lexes_det hb ha] at h2
  split at h1
  · rename_i c; rw [ite_eq_left c] at h2; rw [h1, h2]
  · rename_i c; rw [ite_eq_right c] at h2; exact lexesS_det h1 h2

theorem lexesD_det {x : List UInt8} {t t' : List UInt64} (h : DsSpec.LexesD x t) (h' : DsSpec.LexesD x t') : t = t' := by
  obtain ⟨a, ha, hda⟩ := h
  obtain ⟨b, hb, hdb⟩ := h'
  rw [lexesN_det ha hb, hdb] at hda
  cases hda; rfl

theorem t10_nil : C.t10 [] = [] := by decide

/-- a source text -/
structure SrcC where
  text : List UInt8

open Classical in
/-- the program a text denotes (Lex2Spec, the match desugaring DsSpec, then ParSpec; its numerals typed as in Lean, NumSpec) -/
noncomputable def pOf (x : List UInt8) : Option (List DefA) :=
  if h : ∃ p, ∃ ts, DsSpec.LexesD x ts ∧ ParsesProgram ts p ∧ NumSpec.numOkP p then some (Classical.choose h) else none

theorem pOf_eq {x : List UInt8} {ts : List UInt64} {p : List DefA} (hl : DsSpec.LexesD x ts) (hp : ParsesProgram ts p)
    (hn : NumSpec.numOkP p) : pOf x = some p := by
  have h : ∃ p, ∃ ts, DsSpec.LexesD x ts ∧ ParsesProgram ts p ∧ NumSpec.numOkP p := ⟨p, ts, hl, hp, hn⟩
  unfold pOf; rw [dite_eq_left h]
  obtain ⟨ts', hl', hp', -⟩ := Classical.choose_spec h
  rw [lexesD_det hl hl'] at hp
  unfold ParsesProgram at hp hp'; rw [hp'] at hp; cases hp; rfl

/-- **the meaning of a text** on an input -/
noncomputable def srcRun (s : SrcC) (inp : List UInt8) : Option (List UInt8) :=
  (pOf s.text).bind fun p => (Sem κC p inp).toOption

noncomputable instance : Program SrcC := ⟨srcRun⟩
/-- **the work bound of C's code for a text**: EXPLICIT, the exact threshold `Msp` (RunsDef: the least work size with
which main never runs out of room, at least 16), bounded by `Msp_le` -/
noncomputable def spaceC (x : List UInt8) : List UInt8 → Nat :=
  match pOf x with
  | some p => fun inp => max 16 (Msp p inp)
  | none => fun _ => 0

/-- **C as a compiler** -/
noncomputable def compileC (s : SrcC) : Option CompiledA :=
  if mC s.text ≠ [] ∧ s.text.length ≤ 2 ^ 20 then some ⟨mC s.text, 1, fun inp => [.alloc (spaceC s.text inp)]⟩
  else none

theorem toOption_some {r : Except Stop (List UInt8)} {y : List UInt8} (h : r.toOption = some y) : r = .ok y := by
  cases r <;> simp [Except.toOption] at h; rw [h]
/-- the parser stage, discharged (F) -/
theorem parStage : ParStage := fun _ hW hts => ParInv.parserSound hW hts

/-- the ownership stage, discharged (O) -/
theorem ownStage : OwnStage := fun _ _ hp hb hl h => OwnP.own_stage hp hb hl h

/-- as `compiler_correct`, for any property `Q` of Gen's code and the program that codegen provides -/
theorem compiler_correctG (HB : BndStage)
    (HD : ∀ (ts : List UInt64) (p : List DefA), ParsesProgram ts p → ts.length < 2 ^ 24 → ∀ d ∈ p, Templates.DB d)
    (Q : List UInt8 → List DefA → Prop)
    (HG : ∀ (c : List UInt8) (ts : List UInt64) (p : List DefA), ParsesProgram ts p → ts.length < 2 ^ 24 → LinearK p →
      C.g41 c (serialize p) ≠ [] → Q (C.g41 c (serialize p)) p)
    (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : mC x ≠ []) :
    ∃ ts p, DsSpec.LexesD x ts ∧ ParsesProgram ts p ∧ NumSpec.numOkP p ∧ LinearK p ∧ Q (mC x) p := by
  obtain ⟨-, hm⟩ := mC_ne h
  have hy0 : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) ≠ [] := fun e => h (by rw [hm, e, g41_nil])
  have hoe := o41_ne _ hy0
  have hu0 : C.u10 (C.y16 (C.t10 (C.s10 x))) ≠ [] := by rw [← hoe]; exact hy0
  have hue := u10_ne _ hu0
  have hy : C.y16 (C.t10 (C.s10 x)) ≠ [] := by rw [← hue]; exact hu0
  by_cases h0 : C.t10 (C.s10 x) = []
  · obtain ⟨p, hp, -⟩ := parStage _ ⟨[], by rw [h0]; exact ParSpec.TokG.nil⟩ (by simp [h0]) hy
    rw [h0] at hp; simp [ParsesProgram, refParse_nil] at hp
  · have hs0 : C.s10 x ≠ [] := fun e => h0 (by rw [e]; exact t10_nil)
    have hL := LexSpec.s10_sound x (by omega) _ rfl hs0
    have hb := LexSpec.s10_len x hx
    have hd := DsSpec.t10_sound _ hb (lexesN_tokWF hL) h0
    obtain ⟨hW, hts⟩ := DsSpec.ds_tokWF (lexesN_tokWF hL) hd
    obtain ⟨p, hp, he⟩ := parStage _ hW hts hy
    have hg : C.g41 x (serialize p) ≠ [] := by rw [← he, ← hue, ← hoe, ← hm]; exact h
    have hbd := HB x _ p hp hts hg
    have hsl : (serialize p).length < 2 ^ 64 := by have := ParSerLen.ser_lt hp hts; omega
    have hn := (NumP.u10_sound p (HD _ p hp hts) hsl (by rw [← he]; exact hu0)).1
    have hlin : LinearK p := ownStage _ p hp hbd hsl (by rw [← he, ← hue]; exact hy0)
    refine ⟨_, p, ⟨_, hL, hd⟩, hp, hn, hlin, ?_⟩
    have := HG x _ p hp hts hlin hg
    rw [hm, hoe, hue, he]; exact this

/-- the field bounds `DB` (fields < 2^32, `NB`) for every program Gen accepts -/
def DBStage : Prop := ∀ (c : List UInt8) (ts : List UInt64) (p : List DefA), ParsesProgram ts p →
  ts.length < 2 ^ 24 → LinearK p → C.g41 c (serialize p) ≠ [] → ∀ d ∈ p, Templates.DB d

/-- **`memoryNeeded` is finite and bounded**: for a text denoting a parsed linear program, C's explicit work bound is
at most D's uniform work bound `gen_R` + 30 bytes -/
theorem spaceC_le {x : List UInt8} {ts : List UInt64} {p : List DefA} (hpo : pOf x = some p)
    (hp : ParsesProgram ts p) (hL : LinearK p) (inp : List UInt8) (hin : inp.length ≤ 2 ^ 20) :
    spaceC x inp ≤ Classical.choose (gen_R (genp hp) hL inp hin) + 30 := by
  have hR := Classical.choose_spec (gen_R (genp hp) hL inp hin)
  have := Msp_le (genp hp) inp _ fun T base len h8 h32 hle => by
    obtain ⟨h1, h2⟩ := hR T base len h8 h32 hle
    exact ⟨fun y hy => by obtain ⟨a, l, H', e, -⟩ := h1 y hy; exact ⟨_, _, e⟩, h2⟩
  have h16 := Msp_ge p inp
  unfold spaceC; rw [hpo]; simp only; omega

end NanoMain
