/- Testing/membound/Serve: what is common to the three compilers.  `serves_gen`: a compiler `compileGen gen` satisfies the
clause (`CompileServes`, end of Spec/Alloc.lean) if `gen` gives some code for each of the four texts.  `ends_gen`: a correct compiler that satisfies it
ends each program with its answer, from a start state with exactly `memoryRoom` of work memory.  Only nano's sources. -/
import Parse
import Mean
import Common
import Nano.Main.TopOn

set_option autoImplicit false
namespace MemBound
open Proven.Top Proven.Top.Alloc NanoMain ParSpec

/-! the bytes of the clause's texts are the texts that the proofs are about -/
theorem copy_text : copyProgram.text.toUTF8.toList = copyText := rfl
theorem upper_text : upperProgram.text.toUTF8.toList = upperText := rfl
theorem sum_text : sumProgram.text.toUTF8.toList = sumText := rfl
theorem first_text : firstPlusSixProgram.text.toUTF8.toList = Witness.x2 := rfl

/-! the clause's plain meanings are the meanings that were proved -/
theorem up_byte (b : UInt8) : up b = if 97 ≤ b ∧ b ≤ 122 then b - 32 else b := by
  have : ∀ k : Fin 256, up (UInt8.ofNat k.val)
      = if 97 ≤ UInt8.ofNat k.val ∧ UInt8.ofNat k.val ≤ 122 then UInt8.ofNat k.val - 32 else UInt8.ofNat k.val := by
    decide +kernel
  have h := this ⟨b.toNat, b.toNat_lt⟩
  simpa using h

theorem total_byte : ∀ (l : List UInt8) (a : UInt64),
    (l.foldl (fun a b => a + b.toUInt64) a).toUInt8 = l.foldl (· + ·) a.toUInt8
  | [], a => rfl
  | b :: l, a => by
    rw [List.foldl_cons, List.foldl_cons, total_byte l, UInt64.toUInt8_add, UInt8.toUInt8_toUInt64]

theorem first_byte (x : List UInt8) : Ex1.m x = [x.headD 0 + 6] := by
  have h : x.headD 0 = x.getD 0 0 := by cases x <;> rfl
  show [(Ex1.a (rd x 0) 2).toUInt8] = _
  rw [h]; unfold Ex1.a rd
  rw [UInt64.toUInt8_add, show ((0 : UInt64).toNat) = 0 from rfl, UInt8.toUInt8_toUInt64]; rfl

/-- every named program means the plain function beside its text -/
theorem named_mean : ∀ p ∈ named, ∀ x, x.length ≤ maxInput → srcRun ⟨p.text.toUTF8.toList⟩ x = some (p.meaning x) := by
  intro p hp x hx
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [copy_text]; exact copy_mean x hx
  · rw [upper_text, upper_mean x hx]
    exact congrArg some (List.map_congr_left fun b _ => up_byte b)
  · rw [sum_text, sum_mean x hx]
    show some [(total x).toUInt8] = some [x.foldl (· + ·) 0]
    unfold total; rw [total_byte]; rfl
  · rw [first_text]
    exact (NanoMain.Ex1.cert x).trans (congrArg some (first_byte x))

theorem named_out : ∀ p ∈ named, ∀ x : List UInt8, x.length ≤ maxInput → (p.meaning x).length ≤ maxInput := by
  intro p hp x hx
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hx
  · show (x.map _).length ≤ _; rw [List.length_map]; exact hx
  · show 1 ≤ 2 ^ 20; omega
  · show 1 ≤ 2 ^ 20; omega

theorem named_space : ∀ p ∈ named, ∀ x, x.length ≤ maxInput → spaceC p.text.toUTF8.toList x ≤ memoryRoom x.length := by
  intro p hp x hx
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [copy_text]; exact copy_room x hx
  · rw [upper_text]; exact upper_room x hx
  · rw [sum_text]; exact sum_room x hx
  · rw [first_text]; exact ex1_room x

/-! ## what the back ends are given -/

/-- the four texts, each with the words that the front end hands to a back end -/
def fronts : List (List UInt8 × List UInt64) :=
  [(copyText, serialize (pushProg copyVal)), (upperText, serialize (pushProg upperVal)), (sumText, serialize sumProg),
   (Witness.x2, Witness.a2)]

theorem front_of {x : List UInt8} {a : List UInt64} (hy : C.y16 (C.s10 x) = a) (ht : C.t10 (C.s10 x) = C.s10 x)
    (hu : C.u10 a = a) (ho : C.o41 a = a) : C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x)))) = a :=
  ((congrArg (fun w => C.o41 (C.u10 (C.y16 w))) ht).trans (congrArg (fun w => C.o41 (C.u10 w)) hy)).trans
    ((congrArg C.o41 hu).trans ho)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fronts_ok : ∀ q ∈ fronts, C.l10 q.1 = 1 ∧ C.o41 (C.u10 (C.y16 (C.t10 (C.s10 q.1)))) = q.2 := by
  intro q hq
  simp only [fronts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, front_of copy_parses (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel, front_of upper_parses (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel, front_of sum_parses (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨by decide +kernel, front_of ex1_parses (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- `gen` gives code for each of the four texts, at most 1 MiB of it -/
def Gives (gen : List UInt8 → List UInt8) : Prop :=
  ∀ p ∈ named, gen p.text.toUTF8.toList ≠ [] ∧ (gen p.text.toUTF8.toList).length ≤ 2 ^ 20

/-- it is enough to run the back end `E` on the front end's words -/
theorem gives_of (E : List UInt8 → List UInt64 → List UInt8)
    (h : ∀ q ∈ fronts, (E q.1 q.2).length ≠ 0 ∧ (E q.1 q.2).length ≤ 2 ^ 20) :
    Gives (fun x => if C.l10 x == 1 then E x (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 x))))) else []) := by
  have one : ∀ q ∈ fronts, (if C.l10 q.1 == 1 then E q.1 (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 q.1))))) else [])
      = E q.1 q.2 := by
    intro q hq
    have f := fronts_ok q hq
    rw [ite_eq_left (show (C.l10 q.1 == 1) = true by rw [f.1]; rfl), f.2]
  have fin : ∀ q ∈ fronts, ∀ y, y = q.1 →
      (if C.l10 y == 1 then E y (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 y))))) else []) ≠ [] ∧
      (if C.l10 y == 1 then E y (C.o41 (C.u10 (C.y16 (C.t10 (C.s10 y))))) else []).length ≤ 2 ^ 20 := by
    intro q hq y e
    subst e
    rw [one q hq]
    exact ⟨fun c => (h q hq).1 (by rw [c]; rfl), (h q hq).2⟩
  intro p hp
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact fin _ (List.mem_cons_self ..) _ copy_text
  · exact fin _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ upper_text
  · exact fin _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ sum_text
  · exact fin _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) _
      first_text

theorem named_textLen : ∀ p ∈ named, p.text.toUTF8.toList.length ≤ 2 ^ 20 := by
  intro p hp
  simp only [named, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel

theorem compiled_of {gen : List UInt8 → List UInt8} (g : Gives gen) : ∀ p ∈ named,
    compileGen gen ⟨p.text.toUTF8.toList⟩ = some ⟨gen p.text.toUTF8.toList, 1,
      fun inp => [.alloc (spaceC p.text.toUTF8.toList inp)]⟩ := by
  intro p hp
  unfold compileGen
  exact ite_eq_left ⟨(g p hp).1, named_textLen p hp⟩

theorem serves_gen {gen : List UInt8 → List UInt8} (g : Gives gen) : CompileServes (compileGen gen) SrcC.mk := by
  intro p hp
  refine ⟨named_mean p hp, _, compiled_of g p hp, fun x hx => ?_⟩
  have need : memoryNeeded ⟨gen p.text.toUTF8.toList, 1, fun inp => [.alloc (spaceC p.text.toUTF8.toList inp)]⟩ x
      = spaceC p.text.toUTF8.toList x := by simp [memoryNeeded, peak, inUse]
  rw [need]; exact named_space p hp x hx

/-! ## end to end -/

/-- each named program, on every input up to `maxInput`: the compiler accepts it, and from a correct and loaded start
state with exactly `memoryRoom` of work memory the code returns, reports success (0), with the program's answer -/
def Ends (machine : Machine) (X W : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ p ∈ named, ∀ input : List UInt8, input.length ≤ maxInput →
    ∃ compiled, compile ⟨p.text.toUTF8.toList⟩ = some compiled ∧
    ∃ (s finish : machine.State) (call : Call), StartCorrect machine s call compiled.code input ∧
      LoaderMaps X W s call compiled.code ∧ (p.meaning input).length ≤ call.outputLength ∧ call.workLength = memoryRoom input.length ∧ RunsTo machine call.returnAddress s finish ∧
      (machine.observe finish).register machine.mapping.status = 0 ∧
      readMemory (machine.observe finish) call.outputAddress (p.meaning input).length = some (p.meaning input)

theorem ends_gen {machine : Machine} {X W : machine.State → Nat → Prop} {gen : List UInt8 → List UInt8}
    (correct : CompileCorrectLoaded machine X W (compileGen gen))
    (start : ∀ (code input : List UInt8) (outputLength workLength : Nat), input.length ≤ maxInput →
      StartWitness.Fits (2 ^ 30) code input outputLength workLength →
      ∃ (s : machine.State) (call : Call), StartCorrect machine s call code input ∧ LoaderMaps X W s call code ∧
        call.outputLength = outputLength ∧ call.workLength = workLength)
    (g : Gives gen) : Ends machine X W (compileGen gen) := by
  intro p hp input h
  have compiles := compiled_of g p hp
  refine ⟨_, compiles, ?_⟩
  have len := (g p hp).2
  have ol := named_out p hp input h
  have m : maxInput = 2 ^ 20 := rfl
  have fit : StartWitness.Fits (2 ^ 30) (gen p.text.toUTF8.toList) input (p.meaning input).length
      (memoryRoom input.length) := by
    unfold StartWitness.Fits memoryRoom; omega
  obtain ⟨s, call, hs, hl, ho, hw⟩ := start _ input _ _ h fit
  have need : memoryNeeded ⟨gen p.text.toUTF8.toList, 1, fun inp => [.alloc (spaceC p.text.toUTF8.toList inp)]⟩ input
      = spaceC p.text.toUTF8.toList input := by simp [memoryNeeded, peak, inUse]
  obtain ⟨finish, run, ok, out, -⟩ := correct (α := { l : List UInt8 // l.length ≤ maxInput }) (β := List UInt8)
    ⟨p.text.toUTF8.toList⟩ _ (fun a => p.meaning a.val) Subtype.val id ⟨input, h⟩ s call compiles
    (fun a => named_mean p hp a.val a.property) hs hl (Nat.le_of_eq ho.symm)
    (by show memoryNeeded _ input ≤ _; rw [need, hw]; exact named_space p hp input h)
  exact ⟨s, finish, call, hs, hl, Nat.le_of_eq ho.symm, hw, run, ok, out⟩

/-- PLANTED: that the code gives the copy program's right output and reports `flag` is false for every `flag` but 0 -/
def RightButSays (machine : Machine) (X W : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) (flag : UInt64) : Prop :=
  ∀ (compiled : CompiledA) (input : List UInt8) (s : machine.State) (call : Call), compile ⟨copyProgram.text.toUTF8.toList⟩ = some compiled →
    StartCorrect machine s call compiled.code input → LoaderMaps X W s call compiled.code → (copyProgram.meaning input).length ≤ call.outputLength →
    call.workLength = memoryRoom input.length →
    ∃ finish, RunsTo machine call.returnAddress s finish ∧ (machine.observe finish).register machine.mapping.status = flag ∧
      readMemory (machine.observe finish) call.outputAddress (copyProgram.meaning input).length = some (copyProgram.meaning input)

theorem right_must_say_0 {machine : Machine} {X W : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA} (e : Ends machine X W compile) {flag : UInt64}
    (other : flag ≠ 0) : ¬ RightButSays machine X W compile flag := by
  intro h
  obtain ⟨compiled, hc, s, f, call, hs, hl, ho, hw, run, st, -⟩ := e copyProgram (List.mem_cons_self ..) [0] (by show 1 ≤ 2 ^ 20; omega)
  obtain ⟨f', run', st', -⟩ := h compiled [0] s call hc hs hl ho hw
  exact other (by rw [← st', ← st, run'.unique run])

/-! ## output that does not fit its block (Spec's `CompileReports`) -/

/-- the copy program on every input that is not empty, with an output block of no bytes: a correct and loaded start exists, and the code returns, reports `outputFlag` and length 0,
and changes no memory outside the work block -/
def EndsLong (machine : Machine) (X W : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ input : List UInt8, input ≠ [] → input.length ≤ maxInput →
    ∃ compiled, compile ⟨copyProgram.text.toUTF8.toList⟩ = some compiled ∧
    ∃ (s finish : machine.State) (call : Call), StartCorrect machine s call compiled.code input ∧ LoaderMaps X W s call compiled.code ∧ call.outputLength < input.length ∧
      RunsTo machine call.returnAddress s finish ∧ (machine.observe finish).register machine.mapping.status = outputFlag ∧
      (machine.observe finish).register machine.mapping.outputLength = 0 ∧
      ∀ address, Outside address (call.workAddress, call.workLength) → (machine.observe finish).memory address = (machine.observe s).memory address

theorem ends_long_gen {machine : Machine} {X W : machine.State → Nat → Prop} {gen : List UInt8 → List UInt8}
    (reports : CompileReportsLoaded machine X W (compileGen gen))
    (start : ∀ (code input : List UInt8) (outputLength workLength : Nat), input.length ≤ maxInput →
      StartWitness.Fits (2 ^ 30) code input outputLength workLength →
      ∃ (s : machine.State) (call : Call), StartCorrect machine s call code input ∧ LoaderMaps X W s call code ∧
        call.outputLength = outputLength ∧ call.workLength = workLength)
    (g : Gives gen) : EndsLong machine X W (compileGen gen) := by
  intro input ne h
  have hp : copyProgram ∈ named := List.mem_cons_self ..
  have compiles := compiled_of g _ hp
  refine ⟨_, compiles, ?_⟩
  have len := (g _ hp).2
  have m : maxInput = 2 ^ 20 := rfl
  have fit : StartWitness.Fits (2 ^ 30) (gen copyProgram.text.toUTF8.toList) input 0 (memoryRoom input.length) := by
    unfold StartWitness.Fits memoryRoom; omega
  obtain ⟨s, call, hs, hl, ho, hw⟩ := start _ input _ _ h fit
  have need : memoryNeeded ⟨gen copyProgram.text.toUTF8.toList, 1, fun inp => [.alloc (spaceC copyProgram.text.toUTF8.toList inp)]⟩ input
      = spaceC copyProgram.text.toUTF8.toList input := by simp [memoryNeeded, peak, inUse]
  have long : call.outputLength < input.length := by have := List.length_pos_iff.2 ne; omega
  obtain ⟨finish, run, st, ol, fr, -⟩ := reports (α := { l : List UInt8 // l.length ≤ maxInput }) (β := List UInt8)
    ⟨copyProgram.text.toUTF8.toList⟩ _ (fun a => copyProgram.meaning a.val) Subtype.val id ⟨input, h⟩ s call compiles
    (fun a => named_mean _ hp a.val a.property) hs hl (.inr long)
  rw [ite_eq_right (by show ¬ call.workLength < memoryNeeded _ input; rw [need, hw]; exact Nat.not_lt.2 (named_space _ hp input h))] at st
  exact ⟨s, finish, call, hs, hl, long, run, st, ol, fr⟩

/-- PLANTED: that the code answers a long output with some other status (0 as if all were well, or "out of memory") is false -/
def SaysOther (machine : Machine) (X W : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) (flag : UInt64) : Prop :=
  ∀ (compiled : CompiledA) (input : List UInt8) (s : machine.State) (call : Call), compile ⟨copyProgram.text.toUTF8.toList⟩ = some compiled →
    StartCorrect machine s call compiled.code input → LoaderMaps X W s call compiled.code → call.outputLength < input.length →
    ∃ finish, RunsTo machine call.returnAddress s finish ∧ (machine.observe finish).register machine.mapping.status = flag

theorem says_other_refused {machine : Machine} {X W : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA} (e : EndsLong machine X W compile) {flag : UInt64}
    (other : flag ≠ outputFlag) : ¬ SaysOther machine X W compile flag := by
  intro h
  obtain ⟨compiled, hc, s, f, call, hs, hl, long, run, st, -⟩ := e [0] (by simp) (by show 1 ≤ 2 ^ 20; omega)
  obtain ⟨f', run', st'⟩ := h compiled [0] s call hc hs hl long
  exact other (by rw [← st', ← st, run'.unique run])

/-! ## too little work memory, the output would fit -/

/-- the copy program on every input, with an output block that the answer fits exactly and no work memory: a correct and loaded start exists, and the code returns, reports `oomFlag`
and length 0, and changes no memory outside the work block: the output block is left alone -/
def EndsSmall (machine : Machine) (X W : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) : Prop :=
  ∀ input : List UInt8, input.length ≤ maxInput →
    ∃ compiled, compile ⟨copyProgram.text.toUTF8.toList⟩ = some compiled ∧
    ∃ (s finish : machine.State) (call : Call), StartCorrect machine s call compiled.code input ∧ LoaderMaps X W s call compiled.code ∧ call.outputLength = input.length ∧
      call.workLength = 0 ∧ RunsTo machine call.returnAddress s finish ∧ (machine.observe finish).register machine.mapping.status = oomFlag ∧
      (machine.observe finish).register machine.mapping.outputLength = 0 ∧
      ∀ address, Outside address (call.workAddress, call.workLength) → (machine.observe finish).memory address = (machine.observe s).memory address

theorem ends_small_gen {machine : Machine} {X W : machine.State → Nat → Prop} {gen : List UInt8 → List UInt8}
    (reports : CompileReportsLoaded machine X W (compileGen gen))
    (start : ∀ (code input : List UInt8) (outputLength workLength : Nat), input.length ≤ maxInput →
      StartWitness.Fits (2 ^ 30) code input outputLength workLength →
      ∃ (s : machine.State) (call : Call), StartCorrect machine s call code input ∧ LoaderMaps X W s call code ∧
        call.outputLength = outputLength ∧ call.workLength = workLength)
    (g : Gives gen) : EndsSmall machine X W (compileGen gen) := by
  intro input h
  have hp : copyProgram ∈ named := List.mem_cons_self ..
  have compiles := compiled_of g _ hp
  refine ⟨_, compiles, ?_⟩
  have len := (g _ hp).2
  have m : maxInput = 2 ^ 20 := rfl
  have fit : StartWitness.Fits (2 ^ 30) (gen copyProgram.text.toUTF8.toList) input input.length 0 := by unfold StartWitness.Fits; omega
  obtain ⟨s, call, hs, hl, ho, hw⟩ := start _ input _ _ h fit
  have need : memoryNeeded ⟨gen copyProgram.text.toUTF8.toList, 1, fun inp => [.alloc (spaceC copyProgram.text.toUTF8.toList inp)]⟩ input
      = spaceC copyProgram.text.toUTF8.toList input := by simp [memoryNeeded, peak, inUse]
  have pos : 0 < spaceC copyProgram.text.toUTF8.toList input := by rw [copy_text]; unfold spaceC; rw [copy_gOf]; simp only; omega
  have little : call.workLength < memoryNeeded ⟨gen copyProgram.text.toUTF8.toList, 1, fun inp => [.alloc (spaceC copyProgram.text.toUTF8.toList inp)]⟩ input := by rw [need, hw]; exact pos
  obtain ⟨finish, run, st, ol, fr, -⟩ := reports (α := { l : List UInt8 // l.length ≤ maxInput }) (β := List UInt8)
    ⟨copyProgram.text.toUTF8.toList⟩ _ (fun a => copyProgram.meaning a.val) Subtype.val id ⟨input, h⟩ s call compiles
    (fun a => named_mean _ hp a.val a.property) hs hl (.inl little)
  rw [ite_eq_left little] at st
  exact ⟨s, finish, call, hs, hl, ho, hw, run, st, ol, fr⟩

/-- PLANTED: that the code answers a lack of work memory with some other status is false -/
def SmallSaysOther (machine : Machine) (X W : machine.State → Nat → Prop) (compile : SrcC → Option CompiledA) (flag : UInt64) : Prop :=
  ∀ (compiled : CompiledA) (input : List UInt8) (s : machine.State) (call : Call), compile ⟨copyProgram.text.toUTF8.toList⟩ = some compiled →
    StartCorrect machine s call compiled.code input → LoaderMaps X W s call compiled.code → call.workLength = 0 →
    ∃ finish, RunsTo machine call.returnAddress s finish ∧ (machine.observe finish).register machine.mapping.status = flag

theorem small_other_refused {machine : Machine} {X W : machine.State → Nat → Prop} {compile : SrcC → Option CompiledA} (e : EndsSmall machine X W compile) {flag : UInt64}
    (other : flag ≠ oomFlag) : ¬ SmallSaysOther machine X W compile flag := by
  intro h
  obtain ⟨compiled, hc, s, f, call, hs, hl, -, hw, run, st, -⟩ := e [0] (by show 1 ≤ 2 ^ 20; omega)
  obtain ⟨f', run', st'⟩ := h compiled [0] s call hc hs hl hw
  exact other (by rw [← st', ← st, run'.unique run])

/-! ## the planted mistake: a wrong meaning beside a text is refused -/

/-- the upper-case text with the identity written beside it -/
def wrongProgram : NamedProgram := { upperProgram with meaning := fun x => x }

/-- the clause's demands for the list that holds only the wrong program are false of `compile` -/
def Refused (compile : SrcC → Option CompiledA) : Prop :=
  ¬ ∀ p ∈ [wrongProgram],
    (∀ input, input.length ≤ maxInput → Program.run (SrcC.mk p.text.toUTF8.toList) input = some (p.meaning input)) ∧
    ∃ compiled, compile (SrcC.mk p.text.toUTF8.toList) = some compiled ∧
      ∀ input, input.length ≤ maxInput → memoryNeeded compiled input ≤ memoryRoom input.length

theorem wrong_refused (compile : SrcC → Option CompiledA) : Refused compile := by
  intro h
  have claim := (h wrongProgram (List.mem_singleton_self _)).1 [97] (by show 1 ≤ 2 ^ 20; omega)
  have truth := named_mean upperProgram (List.mem_cons_of_mem _ (List.mem_cons_self ..)) [97] (by show 1 ≤ 2 ^ 20; omega)
  have e : some (upperProgram.meaning [97]) = some ([97] : List UInt8) := truth.symm.trans claim
  revert e; decide

#print axioms serves_gen
#print axioms ends_gen
#print axioms right_must_say_0
#print axioms wrong_refused
#print axioms ends_long_gen
#print axioms says_other_refused
#print axioms ends_small_gen
#print axioms small_other_refused
end MemBound
