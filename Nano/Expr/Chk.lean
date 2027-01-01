/- Nano/Expr/Chk: **the slice, decidably** (EXPR.md §9 step 4). `chkText t e` runs the reference lexer, the match
desugaring, the parser of `pOf`, the numeral check and the emitter on the text `t`, and compares with `e`;
`chk_sound`: `chkText t e = true → InSlice e t`. With the decoder: `chkD e = chkText (decText e) e`, and
`entryD_*`: for every `e` with `chkD e = true`, the code C compiles from `decText e` writes `e`'s Ev value. -/
import Nano.Expr.Entry
import Nano.Expr.DecSpec
import Nano.SelfHost.SrcLink.SrcLink
import Nano.Lexer.NlSound
namespace ExprSpec
open NanoMain ParSpec Proven.Top Proven.Top.Alloc

theorem namesB_ok {e : List (String × X × X)} (h : namesB e = true) : NamesOK (progOf e) := by
  intro n b hl hn
  have hm := lookup_mem _ n b hl
  simp only [progOf, List.map_map] at hm
  have : n ∈ e.map (·.1) := by simpa using hm
  simp only [namesB, List.all_eq_true] at h
  have := h n this
  simp [hn] at this

/-- the computed lexer is sound for the lexer's specification -/
theorem lexN_sound {t : List UInt8} {t0 : List UInt64} (h : lexN t = some t0) : LexSpec.LexesN t t0 := by
  unfold lexN at h
  rcases h1 : lexAll (t.length + 1) t with _ | w <;> rw [h1] at h <;> simp only [Option.bind_none, Option.bind_some] at h
  · cases h
  refine ⟨w, SrcLink.lexAll_sound h1, ?_⟩
  split at h
  · rename_i hb; rw [ite_eq_left hb]; cases h; rfl
  · rename_i hb; rw [ite_eq_right hb]; exact LexSpec.lexS_sound _ _ _ _ _ h

/-- **the slice check**: `t` lexes, desugars, parses (with `m` as main) and passes NumSpec, and its emitted Expr
table is `e` (distinct, non-fragment names; `m : List UInt8 → List UInt8`) -/
def chkText (t : List UInt8) (e : List (String × X × X)) : Bool :=
  match lexN t with
  | none => false
  | some t0 => match DsSpec.ds t0 with
    | none => false
    | some ts => match tokens ts with
      | none => false
      | some toks => match pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with
        | none => false
        | some (ds, as) =>
          (match (ds.map DefI.words).getLast? with | some d => isMain d | none => false) && NumSpec.numOkP as &&
          emitAll (ds.map DefI.words) 0 as (sideLets toks, sideNils toks) == some e &&
          decide (e.map (·.1)).Nodup && namesB e &&
          ((ds.map DefI.words)[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls)

/-- the header with words for bytes is the main def's only if the header itself is -/
theorem isMain_words {d : DefI} (h : isMain (DefI.words d) = true) : isMain d = true := by
  simp only [isMain, DefI.words, Bool.and_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, ?_⟩, h3⟩
  obtain ⟨p, e, hp⟩ := List.map_eq_singleton_iff.1 h2
  rw [e]; cases p <;> simp [wPs] at hp ⊢

theorem chk_sound {t : List UInt8} {e : List (String × X × X)} (h : chkText t e = true) : InSlice e t := by
  unfold chkText at h
  split at h
  · cases h
  rename_i t0 hlex
  split at h
  · cases h
  rename_i ts hds
  split at h
  · cases h
  rename_i toks htok
  split at h
  · cases h
  rename_i ds as hpd
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hmain, hnum⟩, he⟩, hnd⟩, hnm⟩, hsig⟩ := h
  have hpar : ParsesProgram ts as := by
    unfold ParsesProgram refParse
    rw [htok]; simp only [Option.bind_some]; rw [hpd]; simp only [Option.bind_some]
    split
    · rename_i d hd; rw [List.getLast?_map, hd] at hmain; simp only [Option.map_some] at hmain; simp [isMain_words hmain]
    · rename_i hd; rw [List.getLast?_map, hd] at hmain; simp at hmain
  have hp : pOf t = some as := pOf_eq ⟨t0, lexN_sound hlex, hds⟩ hpar hnum
  rcases hdm : (ds.map DefI.words)[as.length - 1]? with _ | dm <;> rw [hdm] at hsig <;> simp at hsig
  obtain ⟨h1, h2, h3⟩ := hsig
  exact ⟨as, ds.map DefI.words, _, dm, hp, he, hnd, namesB_ok hnm, hdm, h1, h2, h3⟩

/-- the decoder's text, as bytes -/
def decText (e : List (String × X × X)) : List UInt8 := ((decProg e).getD "").toUTF8.toList

/-- `e` is in the decodable slice: the decoder's text checks -/
def chkD (e : List (String × X × X)) : Bool := chkText (decText e) e

/-- **the entry point with the decoder**: for every Expr table `e` that passes `chkD`, every input on which `e`'s `m`
has the value `.l v` and the meaning does not stop at the capacity, the code compiled from `decText e` writes `v` -/
theorem entryD {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile)
    {e : List (String × X × X)} (hchk : chkD e = true) {compiled : CompiledA} {inp v : List UInt8}
    {startState : machine.State} {call : Call} (hcomp : compile ⟨decText e⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap (decText e) inp) (hb : NoBig (decText e) inp) (hev : Ev (progOf e) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v :=
  entry_correct H e _ compiled inp v startState call (chk_sound hchk) hcomp hin hc hb hev hstart hfit henough

theorem entryD_loaded {machine : Machine} {Xp Wp : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA}
    (H : CompileCorrectLoaded machine Xp Wp compile)
    {e : List (String × X × X)} (hchk : chkD e = true) {compiled : CompiledA} {inp v : List UInt8}
    {startState : machine.State} {call : Call} (hcomp : compile ⟨decText e⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap (decText e) inp) (hb : NoBig (decText e) inp) (hev : Ev (progOf e) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp)
    (hload : LoaderMaps Xp Wp startState call compiled.code) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v :=
  entry_correct_loaded H e _ compiled inp v startState call (chk_sound hchk) hcomp hin hc hb hev hstart hload hfit henough

end ExprSpec
