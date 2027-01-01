/- C as a compiler, machine-independent: source texts `SrcC` and their meaning `srcRun`
(lex, parse, `Sem κC`), the explicit work bound `spaceC` (`max 16 ∘ Msp`), `compileC` (C's driver `mC`), and
`compiler_correctG` (lexer, parser and ownership stages: an accepted text's code is Gen's code for a parsed linear
program). -/
import Nano.Parser.MainTyP
import Nano.Parser.ParInvRun
import Nano.SelfHost.Bridge.DropTop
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

theorem o41_nil : C.o41 [] = [] := rfl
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
open Classical in
/-- **the program that Gen gets for the parser's program p**: what the ownership stage writes, p with its frees -/
noncomputable def gP (p : List DefA) : Option (List DefA) :=
  if h : ∃ p', C.o41 (serialize p) = serialize p' ∧ StageOut p p' then some (Classical.choose h) else none
theorem gP_eq {p p' : List DefA} (h : C.o41 (serialize p) = serialize p') (hs : StageOut p p') : gP p = some p' := by
  have hc : ∃ p', C.o41 (serialize p) = serialize p' ∧ StageOut p p' := ⟨p', h, hs⟩
  unfold gP; rw [dite_eq_left hc]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hc
  exact congrArg some (serialize_inj (fun d hd => ⟨h2.db d hd, h2.wa d hd⟩) (fun d hd => ⟨hs.db d hd, hs.wa d hd⟩) (h1.symm.trans h))
/-- the program that Gen gets for a text -/
noncomputable def gOf (x : List UInt8) : Option (List DefA) := (pOf x).bind gP

/-- **the work bound of C's code for a text**: EXPLICIT, the exact threshold `Msp` (RunsDef: the least work size with
which main never runs out of room, at least 16) of the program with its frees, bounded by `Msp_le` -/
noncomputable def spaceC (x : List UInt8) : List UInt8 → Nat :=
  match gOf x with
  | some p => fun inp => max 16 (Msp p inp)
  | none => fun _ => 0

/-- **C as a compiler** -/
noncomputable def compileC (s : SrcC) : Option CompiledA :=
  if mC s.text ≠ [] ∧ s.text.length ≤ 2 ^ 20 then some ⟨mC s.text, 1, fun inp => [.alloc (spaceC s.text inp)]⟩
  else none

/-- `compileC` is what C's driver gives on every text that fits in memory, also on one of more than 1 MiB: C itself refuses that (`LaySpec.l10_small`) -/
theorem compileC_mC {x : List UInt8} (hx : x.length < 2 ^ 64) : (compileC ⟨x⟩).map (·.code) = if mC x = [] then none else some (mC x) := by
  unfold compileC
  by_cases h : mC x = []
  · simp [h]
  · simp [h, LaySpec.l10_small hx (mC_ne h).1]

theorem toOption_some {r : Except Stop (List UInt8)} {y : List UInt8} (h : r.toOption = some y) : r = .ok y := by
  cases r <;> simp [Except.toOption] at h; rw [h]
/-- the parser stage, discharged (F) -/
theorem parStage : ParStage := fun _ hW hts => ParInv.parserSound hW hts

/-- the tokens of an accepted text are what the lexer and the desugaring give -/
theorem lexes_of {x : List UInt8} (hx : x.length ≤ 2 ^ 20) (h : mC x ≠ []) : DsSpec.LexesD x (C.t10 (C.s10 x)) := by
  obtain ⟨-, hm⟩ := mC_ne h
  have hy0 : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) ≠ [] := fun e => h (by rw [hm, e, g41_nil])
  have hu0 : C.u10 (C.y16 (C.t10 (C.s10 x))) ≠ [] := fun e => hy0 (by rw [e]; exact o41_nil)
  have hy : C.y16 (C.t10 (C.s10 x)) ≠ [] := by rw [← u10_ne _ hu0]; exact hu0
  have h0 : C.t10 (C.s10 x) ≠ [] := fun h0 => by
    obtain ⟨p, hp, -⟩ := parStage _ ⟨[], by rw [h0]; exact ParSpec.TokG.nil⟩ (by simp [h0]) hy
    rw [h0] at hp; simp [ParsesProgram, refParse_nil] at hp
  have hL := LexSpec.s10_sound x (by omega) _ rfl (fun e => h0 (by rw [e]; exact t10_nil))
  exact ⟨_, hL, DsSpec.t10_sound _ (LexSpec.s10_len x hx) (lexesN_tokWF hL) h0⟩

/-- **an accepted text**: its tokens, its program p, and the program p' with frees that the ownership stage makes of p and Gen gets; `HB`: the bounds of the parser's programs -/
theorem compiler_correctG (HB : ∀ (ts : List UInt64) (p : List DefA), ParsesProgram ts p → ts.length < 2 ^ 24 → OwnWF.Bnd p ∧ ∀ d ∈ p, Templates.DB d)
    (x : List UInt8) (hx : x.length ≤ 2 ^ 20) (h : mC x ≠ []) :
    ∃ ts p p', DsSpec.LexesD x ts ∧ ParsesProgram ts p ∧ NumSpec.numOkP p ∧ pOf x = some p ∧ StageOut p p' ∧ gOf x = some p' ∧
      C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) = serialize p' ∧ mC x = C.g41 x (serialize p') := by
  obtain ⟨-, hm⟩ := mC_ne h
  have hy0 : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) ≠ [] := fun e => h (by rw [hm, e, g41_nil])
  have hu0 : C.u10 (C.y16 (C.t10 (C.s10 x))) ≠ [] := fun e => hy0 (by rw [e]; exact o41_nil)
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
    obtain ⟨hbd, hDB⟩ := HB _ p hp hts
    have hsl := ParSerLen.ser_lt hp hts
    have hn := (NumP.u10_sound p hDB (by omega) (by rw [← he]; exact hu0)).1
    have hpo := pOf_eq ⟨_, hL, hd⟩ hp hn
    obtain ⟨p1, e1, h1⟩ := stage_ok hp hbd hDB hsl (by rw [← he, ← hue]; exact hy0)
    have eo : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) = serialize p1 := (congrArg C.o41 (hue.trans he)).trans e1
    exact ⟨_, p, p1, ⟨_, hL, hd⟩, hp, hn, hpo, h1, by unfold gOf; rw [hpo]; exact gP_eq e1 h1, eo, hm.trans (congrArg (C.g41 x) eo)⟩

/-- **`memoryNeeded` is finite and bounded**: for the program that Gen gets, C's explicit work bound is
at most D's uniform work bound `gen_R` + 38 bytes -/
theorem spaceC_le {x : List UInt8} {p : List DefA} (hpo : gOf x = some p)
    (hp : GenP p) (hL : LinearK p) (inp : List UInt8) (hin : inp.length < 2 ^ 64) :
    spaceC x inp ≤ Classical.choose (gen_R hp (OvOK.none hp hL) inp hin) + 38 := by
  have hR := Classical.choose_spec (gen_R hp (OvOK.none hp hL) inp hin)
  have := Msp_le hp inp _ fun T base len h8 h32 hle => by
    obtain ⟨h1, h2⟩ := hR T base len h8 h32 hle
    exact ⟨fun y hy => by obtain ⟨a, l, H', e, -⟩ := h1 y hy; exact ⟨_, _, e⟩, h2⟩
  have h16 := Msp_ge (ov := fun _ => none) p inp
  unfold spaceC; rw [hpo]; simp only [Msp]; omega

end NanoMain
