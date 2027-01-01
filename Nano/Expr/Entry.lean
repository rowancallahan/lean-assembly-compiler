/- Nano/Expr/Entry: **the back-end Expr entry point** (EXPR.md §9, step 4 for a given text). An Expr program `e` is in
the slice with text `t` (`InSlice`) when `t` denotes an AST `p` whose emitted Expr table is `e`. Then, on any machine
with the owner's `CompileCorrect` (or `CompileCorrectLoaded`): for every input on which `e`'s `m` has the value
`.l v` (`Ev`) and the meaning stops neither at the capacity nor at a Nat of 2^64 or more, the code C compiles from `t` writes `v`. The decoder D
(Dec.lean, DecSpec.lean) produces `t` from `e`; instance: Arm/apc/Blocks/ExprDM.lean (`entry_armDM`). -/
import Nano.Expr.EvSem
import Nano.Main.NatStop
namespace ExprSpec
open NanoMain ParSpec Proven.Top Proven.Top.Alloc

theorem lookup_mem : ∀ (P : Prog) (n : String) (b : X), P.lookup n = some b → n ∈ P.map (·.1)
  | [], _, _, h => by simp [List.lookup] at h
  | (k, x) :: P, n, b, h => by
    unfold List.lookup at h
    split at h
    · rename_i hk; simp at hk; simp [hk]
    · exact List.mem_cons_of_mem _ (lookup_mem P n b h)

/-- `e` is the emitted Expr table of the program text `t` -/
def InSlice (e : List (String × X × X)) (t : List UInt8) : Prop :=
  ∃ p ds st dm, pOf t = some p ∧ emitAll ds 0 p st = some e ∧
    (e.map (·.1)).Nodup ∧ NamesOK (progOf e) ∧ ds[p.length - 1]? = some dm ∧ dm.name = [109] ∧
    dm.params = [.inp] ∧ dm.res = .ls

/-- the meaning of `t` on `inp` does not stop at Gen's buffer capacity -/
def NoCap (t inp : List UInt8) : Prop := ∀ p, pOf t = some p → Sem κC p inp ≠ .error .cap

/-- **the program `t` has `+` or `*` on `Nat`s**: read from its text, as the compiler reads it.  The other operations cannot make a number of 2^64 or more from
smaller ones -/
def UsesNat (t : List UInt8) : Bool :=
  match ((lexN t).bind DsSpec.ds).bind refParse with
  | some p => p.any fun d => !nb d.body
  | none => false

/-- **the program `t` on the input `inp` computes no `Nat` of 2^64 or more**, however long its lists may become.  `BigNat`: `Sem` stops for such a number -/
def NoBig (t inp : List UInt8) : Prop := ∀ p, pOf t = some p → ¬ BigNat p inp

/-- the Ev value is the text's meaning -/
theorem slice_run {e : List (String × X × X)} {t inp v : List UInt8} (hs : InSlice e t) (hin : inp.length < 2 ^ 64)
    (hc : NoCap t inp) (hb : NoBig t inp) (hev : Ev (progOf e) [.l inp] mainX (.l v)) : srcRun ⟨t⟩ inp = some v := by
  obtain ⟨p, ds, st, dm, hp, he, hnd, hn, hm, hmn, hmp, hmr⟩ := hs
  rcases ev_sem (κ := κC) hp he hnd hn hm hmn hmp hmr hin (by decide) hev with h | h | h
  · simp [srcRun, hp, h, Except.toOption]
  · exact absurd h (hc p hp)
  · exact absurd ⟨κC, h⟩ (hb p hp)

/-- **entry point**: for every Expr `e` in the slice (text `t`), every input and every value `v` of `e`'s `m` on it,
the machine code compiled from `t` writes `v` -/
def EntryCorrect (machine : Machine) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ (e : List (String × X × X)) (t : List UInt8) (compiled : CompiledA) (inp v : List UInt8)
    (startState : machine.State) (call : Call),
    InSlice e t → compile ⟨t⟩ = some compiled → inp.length < 2 ^ 64 → NoCap t inp → NoBig t inp →
    Ev (progOf e) [.l inp] mainX (.l v) →
    StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
    memoryNeeded compiled inp ≤ call.workLength →
    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v

/-- `EntryCorrect` with a loader contract -/
def EntryCorrectLoaded (machine : Machine) (Xp Wp : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) :
    Prop :=
  ∀ (e : List (String × X × X)) (t : List UInt8) (compiled : CompiledA) (inp v : List UInt8)
    (startState : machine.State) (call : Call),
    InSlice e t → compile ⟨t⟩ = some compiled → inp.length < 2 ^ 64 → NoCap t inp → NoBig t inp →
    Ev (progOf e) [.l inp] mainX (.l v) →
    StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
    v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v

theorem entry_correct {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile) :
    EntryCorrect machine compile := by
  intro e t compiled inp v startState call hs hcomp hin hc hb hev hstart hfit henough
  have hcomp' : Computes (⟨t⟩ : SrcC) (fun _ : Unit => v) (fun _ => inp) id := fun _ => slice_run hs hin hc hb hev
  obtain ⟨fs, hrun, -, hmem, -⟩ :=
    H (β := List UInt8) ⟨t⟩ compiled (fun _ : Unit => v) (fun _ => inp) id () startState call hcomp hcomp' hstart
      hfit henough
  exact ⟨fs, hrun, hmem⟩

theorem entry_correct_loaded {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile) :
    EntryCorrectLoaded machine Xp Wp compile := by
  intro e t compiled inp v startState call hs hcomp hin hc hb hev hstart hload hfit henough
  have hcomp' : Computes (⟨t⟩ : SrcC) (fun _ : Unit => v) (fun _ => inp) id := fun _ => slice_run hs hin hc hb hev
  obtain ⟨fs, hrun, -, hmem, -⟩ :=
    H (β := List UInt8) ⟨t⟩ compiled (fun _ : Unit => v) (fun _ => inp) id () startState call hcomp hcomp' hstart
      hload hfit henough
  exact ⟨fs, hrun, hmem⟩

end ExprSpec
