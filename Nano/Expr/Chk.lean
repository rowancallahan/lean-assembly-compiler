/- Nano/Expr/Chk: **the slice, decidably** (EXPR.md §9 step 4). `chkText t e` runs the reference lexer, the match
desugaring, the parser of `pOf`, the numeral check and the emitter on the text `t`, and compares with `e`;
`chk_sound`: `chkText t e = true → InSlice e t`. With the decoder: `chkD e = chkText (decText e) e`, and
`entryD_*`: for every `e` with `chkD e = true`, the code C compiles from `decText e` writes `e`'s Ev value. -/
import Nano.Expr.Entry
import Nano.Expr.EmitInv
import Nano.Expr.DecSpec
import Nano.SelfHost.SrcLink.SrcLink
namespace ExprSpec
open NanoMain ParSpec Proven.Top Proven.Top.Alloc

theorem namesB_ok {e : List (String × X × X)} (h : namesB e = true) : NamesOK (progOf e) := by
  intro n b hl hn
  have hm := lookup_mem _ n b hl
  simp only [progOf, List.map_map] at hm
  have : n ∈ e.map (·.1) := by simpa using hm
  simp only [namesB, List.all_eq_true] at h
  have := h n this
  simp [List.contains_iff_mem, hn] at this

/-- **the slice check**: `t` lexes, desugars, parses (with `m` as main) and passes NumSpec, and its emitted Expr
table is `e` (distinct, non-fragment names; `m : List UInt8 → List UInt8`) -/
def chkText (t : List UInt8) (e : List (String × X × X)) : Bool :=
  match lexAll (t.length + 1) t with
  | none => false
  | some t0 => match DsSpec.ds t0 with
    | none => false
    | some ts => match tokens ts with
      | none => false
      | some toks => match pDefs (8 * toks.length + 8) (toks.length + 1) [] toks with
        | none => false
        | some (ds, as) =>
          (match ds.getLast? with | some d => isMain d | none => false) && NumSpec.numOkP as &&
          emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) == some e &&
          decide (e.map (·.1)).Nodup && namesB e &&
          (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls)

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
    · rename_i d hd; rw [hd] at hmain; simp at hmain; simp [hmain]
    · rename_i hd; rw [hd] at hmain; simp at hmain
  have hp : pOf t = some as := pOf_eq ⟨t0, SrcLink.lexAll_sound hlex, hds⟩ hpar hnum
  rcases hdm : ds[as.length - 1]? with _ | dm <;> rw [hdm] at hsig <;> simp at hsig
  obtain ⟨h1, h2, h3⟩ := hsig
  exact ⟨as, ds, _, dm, hp, he, hnd, namesB_ok hnm, hdm, h1, h2, h3⟩

/-- the decoder's text, as bytes -/
def decText (e : List (String × X × X)) : List UInt8 := ((decProg e).getD "").toUTF8.toList

/-- `e` is in the decodable slice: the decoder's text checks -/
def chkD (e : List (String × X × X)) : Bool := chkText (decText e) e

/-- **the entry point with the decoder**: for every Expr table `e` that passes `chkD`, every input on which `e`'s `m`
has the value `.l v` and the meaning does not stop at the capacity, the code compiled from `decText e` writes `v` -/
theorem entryD {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile)
    {e : List (String × X × X)} (hchk : chkD e = true) {compiled : CompiledA} {inp v : List UInt8}
    {startState : machine.State} {call : Call} (hcomp : compile ⟨decText e⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap (decText e) inp) (hev : Ev (progOf e) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, Runs machine startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v :=
  entry_correct H e _ compiled inp v startState call (chk_sound hchk) hcomp hin hc hev hstart hfit henough

theorem entryD_loaded {machine : Machine} {Xp Wp : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA}
    (H : CompileCorrectLoaded machine Xp Wp compile)
    {e : List (String × X × X)} (hchk : chkD e = true) {compiled : CompiledA} {inp v : List UInt8}
    {startState : machine.State} {call : Call} (hcomp : compile ⟨decText e⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap (decText e) inp) (hev : Ev (progOf e) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp)
    (hload : LoaderMaps Xp Wp startState call compiled.code) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, Runs machine startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v :=
  entry_correct_loaded H e _ compiled inp v startState call (chk_sound hchk) hcomp hin hc hev hstart hload hfit henough

/-- **the compiler's front end runs the slice check**: an accepted source passes `chkText` against its own table -/
theorem chkText_of_emitXs {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    chkText src o = true := by
  obtain ⟨t0, ts, toks, ds, as, h1, h2, h3, hpd, hm, hn, he, hnd, -, hnb, hsg⟩ := emitXs_inv h
  unfold chkText
  rw [h1]; simp only; rw [h2]; simp only; rw [h3]; simp only; rw [hpd]; simp only
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hm, hn⟩, he⟩, hnd⟩, hnb⟩, hsg⟩

/-- **the entry point on the source**: for every source `src` the compiler accepts (`emitXs src = .ok o`), every
input on which `o`'s `m` has the value `.l v` and the meaning does not stop at the capacity, the code compiled from
`src` writes `v`. No decoder, no separate check. -/
theorem entrySrc {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile)
    {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o) {compiled : CompiledA}
    {inp v : List UInt8} {startState : machine.State} {call : Call} (hcomp : compile ⟨src⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap src inp) (hev : Ev (progOf o) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, Runs machine startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v :=
  entry_correct H o src compiled inp v startState call (chk_sound (chkText_of_emitXs hemit)) hcomp hin hc hev hstart
    hfit henough

theorem entrySrc_loaded {machine : Machine} {Xp Wp : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA}
    (H : CompileCorrectLoaded machine Xp Wp compile)
    {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o) {compiled : CompiledA}
    {inp v : List UInt8} {startState : machine.State} {call : Call} (hcomp : compile ⟨src⟩ = some compiled)
    (hin : inp.length < 2 ^ 64) (hc : NoCap src inp) (hev : Ev (progOf o) [.l inp] mainX (.l v))
    (hstart : StartCorrect machine startState call compiled.code inp)
    (hload : LoaderMaps Xp Wp startState call compiled.code) (hfit : v.length ≤ call.outputLength)
    (henough : memoryNeeded compiled inp ≤ call.workLength) :
    ∃ finishState, Runs machine startState finishState ∧
      readMemory (machine.observe finishState) call.outputAddress v.length = some v :=
  entry_correct_loaded H o src compiled inp v startState call (chk_sound (chkText_of_emitXs hemit)) hcomp hin hc hev
    hstart hload hfit henough

end ExprSpec
