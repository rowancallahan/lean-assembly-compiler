/- Main/Side/NatWitness: the condition on numbers in the headline theorem (`UsesNat src = true → NoBig src input`) says something: for one named program with `+ * / %` on `Nat`, whose
numbers grow with the input, it holds on exactly the inputs of at most 64 bytes.  On these the code ends with the answer of Lean's own `m`; on every longer one it stops with status −75.
Both are proved for every compiler with `CompileOutcome`, so on RISC-V, ARM and x86-64 (`nano_outcome_*` have the instances). -/
import CleanStop
namespace NatWitness
open ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc

open Lean Elab Command in
/-- `program t "..."`: the text as bytes, and the definitions that Lean makes of the SAME text -/
elab "program " n:ident s:str : command => do
  elabCommand (← `(def $n : List UInt8 := ($s).toUTF8.data.toList))
  let c := Parser.mkInputContext s.getString "program"; let mut st : Parser.ModuleParserState := {}
  while st.pos < s.getString.rawEndPos do
    let sc := (← get).scopes.head!
    let (cmd, st', msgs) := Parser.parseCommand c { env := ← getEnv, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls } st {}
    if msgs.hasErrors then throwErrorAt s "{← msgs.toList.mapM (·.toString)}"
    unless Parser.isTerminalCommand cmd do elabCommand cmd
    st := st'

/- `f` doubles a number and adds 1, once for each byte of the input: 2^length - 1.  `b` writes the lowest 64 binary digits, the last one first. -/
program src "def f : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => f n (s * 2 + 1)
def b : Nat → List UInt8 → List UInt8 → Nat → List UInt8
  | 0, x, o, v => o
  | n + 1, x, o, v => b n x (put o (if v % 2 == 1 then 49 else 48)) (v / 2)
def m (x : List UInt8) : List UInt8 := b 64 x [] (f (len' x) 0)
"

open Lean Elab Tactic in
/-- both sides are the same by computing; the kernel computes -/
elab "computes" : tactic => liftMetaFinishingTactic fun g => do
  let some (_, a, _) := (← g.getType).eq? | throwError "not an equation"
  g.assign (← Meta.mkEqRefl a)

/-! ## what nano reads -/
def dF : DefA := ⟨0, 2, 2, 1, 1, .loop (.loc 1 1) (.cont (.prim 11 [.prim 13 [.loc 1 1, .const 2], .const 1]))⟩
def dB : DefA := ⟨1, 3, 3, 1, 1, .loop (.loc 1 1) (.cont (.pair [.prim 4 [.loc 1 1, .ite 1 (.pair [.bin 10 (.loc 2 1) (.const 2)]) (.const 1) (.const 49) (.const 48)],
  .pair [.bin 9 (.loc 2 1) (.const 2)]]))⟩
def dM : DefA := ⟨2, 0, 0, 0, 1, .call 1 [.const 64, .prim 5 [], .call 0 [.prim 1 [], .const 0]]⟩
def prog : List DefA := [dF, dB, dM]

theorem usesNat : UsesNat src = true := by decide +kernel
theorem reads : ((lexN src).bind DsSpec.ds).bind refParse = some prog := by computes
theorem pOf_eq_prog : pOf src = some prog := by
  have r := reads
  rcases h0 : lexN src with _ | t0
  · rw [h0] at r; cases r
  rw [h0, Option.bind_some] at r
  rcases h1 : DsSpec.ds t0 with _ | ts
  · rw [h1] at r; cases r
  rw [h1, Option.bind_some] at r
  exact pOf_eq ⟨t0, lexN_sound h0, h1⟩ r (by decide +kernel)

/-! ## its meaning -/
theorem f_eq : ∀ n s, f n s = (s + 1) * 2 ^ n - 1
  | 0, s => by simp [f]
  | n + 1, s => by rw [f, f_eq n, Nat.pow_succ]; congr 1; rw [show s * 2 + 1 + 1 = (s + 1) * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2]
theorem f_ge (n s : Nat) : s ≤ f n s := by
  rw [f_eq]; have := Nat.le_mul_of_pos_right (s + 1) (Nat.two_pow_pos n); omega

macro "run" l:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [ev, evL, val, NanoMain.prim, bind, Except.bind, pure, Except.pure, setSlots, List.length_cons, List.length_nil,
  List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, List.append_nil, Nat.reduceAdd, Nat.reduceLeDiff, ite_true, Nat.zero_add, Nat.le_refl, List.drop_nil, List.take_nil] $[$l]?)

/-- the loop of `f`, from what its two arms do -/
theorem loopF {fz fs : List W → Out} (hz : ∀ a s, fz [.w a, .w s] = .ok (.inl [.w s]))
    (hs : ∀ a s : UInt64, fs [.w a, .w s] = if s.toNat * 2 + 1 < 2 ^ 64 then .ok (.inr [.w (s * 2 + 1)]) else .error .big) : ∀ (n : Nat) (a s : UInt64),
    loopRun fz fs n [.w a, .w s] = if f n s.toNat < 2 ^ 64 then .ok [.w (UInt64.ofNat (f n s.toNat))] else .error .big
  | 0, a, s => by simp only [loopRun, hz, val]; rw [f, ite_eq_left s.toNat_lt, UInt64.ofNat_toNat]
  | n + 1, a, s => by
    have hg := f_ge n (s.toNat * 2 + 1)
    have e1 : setSlots [.w a, .w s] 0 [.w (UInt64.ofNat n)] = .ok [.w (UInt64.ofNat n), .w s] := rfl
    simp only [loopRun, e1, bind, Except.bind, hs]
    by_cases h : s.toNat * 2 + 1 < 2 ^ 64
    · have e : (s * 2).toNat = s.toNat * 2 := by rw [UInt64.toNat_mul, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      have e' : (s * 2 + 1).toNat = s.toNat * 2 + 1 := by rw [UInt64.toNat_add, e, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
      have e2 : setSlots [.w (UInt64.ofNat n), .w s] 1 [.w (s * 2 + 1)] = .ok [.w (UInt64.ofNat n), .w (s * 2 + 1)] := rfl
      simp only [ite_eq_left h, e2]
      rw [loopF hz hs n, e', f]
    · rw [ite_eq_right h, f, ite_eq_right (by omega)]

/-- a digit, as nano computes it -/
def dig (v : UInt64) : UInt64 := if v.toNat % 2 == 1 then 49 else 48
/-- the loop of `b` -/
theorem loopB {fz fs : List W → Out} {κ : Nat} (x : List UInt8) (hz : ∀ a o v, fz [.w a, .b o, .w v] = .ok (.inl [.b o]))
    (hs : ∀ (a : UInt64) (o : List UInt64) (v : UInt64), o.length < κ → fs [.w a, .b o, .w v] = .ok (.inr [.b (o ++ [dig v]), .w (v / 2)])) :
    ∀ (n : Nat) (a v : UInt64) (o : List UInt64), o.length + n ≤ κ →
      ∃ l, loopRun fz fs n [.w a, .b o, .w v] = .ok [.b l] ∧ l.map UInt64.toUInt8 = b n x (o.map UInt64.toUInt8) v.toNat
  | 0, a, v, o, _ => ⟨o, by simp only [loopRun, hz, val], rfl⟩
  | n + 1, a, v, o, h => by
    obtain ⟨l, h1, h2⟩ := loopB x hz hs n (UInt64.ofNat n) (v / 2) (o ++ [dig v]) (by simp; omega)
    have e1 : setSlots [.w a, .b o, .w v] 0 [.w (UInt64.ofNat n)] = .ok [.w (UInt64.ofNat n), .b o, .w v] := rfl
    have e2 : setSlots [.w (UInt64.ofNat n), .b o, .w v] 1 [.b (o ++ [dig v]), .w (v / 2)] = .ok [.w (UInt64.ofNat n), .b (o ++ [dig v]), .w (v / 2)] := rfl
    refine ⟨l, ?_, ?_⟩
    · simp only [loopRun, e1, bind, Except.bind, hs _ _ _ (show o.length < κ by omega), e2]; exact h1
    · rw [h2, b]; unfold dig; cases (v.toNat % 2 == 1) <;> simp [put, UInt64.toNat_div]

theorem stepF (cx : Ctx) (a s : UInt64) : ev cx (.cont (.prim 11 [.prim 13 [.loc 1 1, .const 2], .const 1])) [.w a, .w s] =
    if s.toNat * 2 + 1 < 2 ^ 64 then .ok (.inr [.w (s * 2 + 1)]) else .error .big := by
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  run; rw [h2]
  by_cases h : s.toNat * 2 < 2 ^ 64
  · have e : (s * 2).toNat = s.toNat * 2 := by rw [UInt64.toNat_mul, h2, Nat.mod_eq_of_lt h]
    rw [ite_eq_left h]; run; rw [e, h1]
    by_cases h' : s.toNat * 2 + 1 < 2 ^ 64
    · simp only [ite_eq_left h']
    · simp only [ite_eq_right h']
  · rw [ite_eq_right h, ite_eq_right (by omega)]
theorem stepB (cx : Ctx) (a : UInt64) (o : List UInt64) (v : UInt64) (h : o.length < cx.κ) : ev cx (.cont (.pair [.prim 4 [.loc 1 1, .ite 1 (.pair [.bin 10 (.loc 2 1) (.const 2)])
      (.const 1) (.const 49) (.const 48)], .pair [.bin 9 (.loc 2 1) (.const 2)]])) [.w a, .b o, .w v] = .ok (.inr [.b (o ++ [dig v]), .w (v / 2)]) := by
  have e : CmpTab.sem 1 (v % 2) 1 = (v.toNat % 2 == 1) := by
    rw [Bool.eq_iff_iff]; simp [CmpTab.sem, ← UInt64.toNat_inj]
  have b10 : ∀ x y : UInt64, binop 10 x y = .ok (x % y) := fun _ _ => rfl
  have b9 : ∀ x y : UInt64, binop 9 x y = .ok (x / y) := fun _ _ => rfl
  have c1 : CmpTab.CmpOk 1 := by decide
  run; simp only [b10, b9, ite_eq_left c1, e]; unfold dig
  cases (v.toNat % 2 == 1) <;> simp [push, h]

theorem ev_loop (cx : Ctx) (z t : Nd) (n : UInt64) (r : List W) : ev cx (.loop z t) (.w n :: r) = (do return .inl (← loopRun (ev cx z) (ev cx t) n.toNat (.w n :: r)) : Out) := by
  simp only [ev]

theorem defF (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (n s : UInt64) :
    defMeanX inp κC ms dF [.w n, .w s] = if f n.toNat s.toNat < 2 ^ 64 then .ok [.w (UInt64.ofNat (f n.toNat s.toNat))] else .error .big := by
  rw [defMeanX, defMeanR_eq]
  simp only [defMean, dF, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl, and_self, ite_true, Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [ev_loop, loopF (fun _ _ => rfl) (stepF _)]
  split <;> rfl
theorem defB (inp : List UInt8) (ms : List (List W → Except Stop (List W))) (v : UInt64) :
    ∃ l, defMeanX inp κC ms dB [.w 64, .b [], .w v] = .ok [.b l] ∧ l.map UInt64.toUInt8 = b 64 inp [] v.toNat := by
  rw [defMeanX, defMeanR_eq]
  simp only [defMean, dB, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.le_refl, and_self, ite_true, Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [ev_loop, show (64 : UInt64).toNat = 64 from rfl]
  generalize ms ++ _ = ms'
  obtain ⟨l, h1, h2⟩ := loopB (κ := κC) (fz := ev ⟨inp, κC, ms'⟩ (.loc 1 1)) inp (fun _ _ _ => rfl) (stepB ⟨inp, κC, ms'⟩) 64 64 v [] (by unfold κC; simp)
  exact ⟨l, by rw [h1]; rfl, h2⟩

theorem sem_eq {inp : List UInt8} (h : inp.length < 2 ^ 64) : Sem κC prog inp = if inp.length ≤ 64 then .ok (m inp) else .error .big := by
  have hv : f inp.length 0 = 2 ^ inp.length - 1 := by rw [f_eq]; omega
  have hn : (inp.length.toUInt64).toNat = inp.length := UInt64.toNat_ofNat_of_lt' h
  have h0 : (0 : UInt64).toNat = 0 := rfl
  obtain ⟨l, h1, h2⟩ := defB inp [defMeanX inp κC [] dF] (UInt64.ofNat (2 ^ inp.length - 1))
  have hm : ∀ f g, defMeanX inp κC [f, g] dM = defMean inp κC [f, g] dM := fun f g => defMeanX_noself inp κC [f, g] dM rfl
  simp only [Sem, prog, means, List.nil_append, List.cons_append, List.getLast?_cons_cons, List.getLast?_singleton, hm]
  simp only [defMean, dM, List.length_nil, Nat.le_refl, and_self, ite_true, List.replicate_zero, List.append_nil, Nat.sub_self]
  simp only [ev, evL, NanoMain.prim, bind, Except.bind, pure, Except.pure, val, List.nil_append, List.append_nil, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, defF, hn, h0, hv]
  by_cases h64 : inp.length ≤ 64
  · have hp : 2 ^ inp.length ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h64
    have hp' : 2 ^ inp.length - 1 < 2 ^ 64 := by omega
    simp only [ite_eq_left hp', ite_eq_left h64, h1, List.length_cons, List.length_nil, Nat.zero_add, ite_true]
    rw [h2, UInt64.toNat_ofNat_of_lt' hp', m, len', hv]
  · have hp : 2 ^ 65 ≤ 2 ^ inp.length := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [ite_eq_right (show ¬ (2 ^ inp.length - 1 < 2 ^ 64) by omega), ite_eq_right h64]

/-! ## what the two theorems of the headline say of it -/
/-- **the numbers stay below 2^64 on exactly the inputs of at most 64 bytes** -/
theorem noBig_iff {input : List UInt8} (h : input.length < 2 ^ 64) : NoBig src input ↔ input.length ≤ 64 := by
  have e := sem_eq h
  constructor
  · intro hn
    refine Classical.byContradiction fun hl => hn prog pOf_eq_prog ⟨κC, ?_⟩
    rw [e, ite_eq_right hl]
  · intro hl p hp hb
    cases pOf_eq_prog.symm.trans hp
    obtain ⟨ts, hq⟩ := pOf_parses hp
    exact hb.not_ok (genp hq).self κC (m input) (by rw [e, ite_eq_left hl])

variable {machine : Machine} {ld : machine.State → Call → List UInt8 → List UInt8 → Prop} {compile : SrcC → Option CompiledA} {compiled : CompiledA} {input : List UInt8}
  {startState : machine.State} {call : Call}
/-- **on at most 64 bytes the code ends with the answer of Lean's `m`** -/
theorem answers (H : CompileOutcome machine ld compile) (hc : compile (SrcC.mk src) = some compiled) (hs : StartCorrect machine startState call compiled.code input)
    (hl : ld startState call compiled.code input) (hm : memoryNeeded compiled input ≤ call.workLength) (ho : (m input).length ≤ call.outputLength) (h : input.length ≤ 64) :
    ∃ finishState, EndsWith machine startState call (m input) finishState :=
  (((H src compiled input startState call ⟨hc, hs, hl⟩).2 hm prog pOf_eq_prog).2.2 (m input) (by rw [sem_eq (by omega), ite_eq_left h])).2.1 ho
/-- **on every longer input it stops with status −75** -/
theorem stops (H : CompileOutcome machine ld compile) (hc : compile (SrcC.mk src) = some compiled) (hs : StartCorrect machine startState call compiled.code input)
    (hl : ld startState call compiled.code input) (hm : memoryNeeded compiled input ≤ call.workLength) (h : 64 < input.length) :
    ∃ finishState, StopsWith machine bigStatus startState call finishState :=
  (Joint.nano_stop_big machine ld compile H src compiled input startState call
    ⟨hc, fun hn => absurd ((noBig_iff (Nat.lt_of_le_of_lt hs.inputSmall (by decide))).1 hn) (by omega), hs, hl, hm⟩).2
end NatWitness
#print axioms NatWitness.noBig_iff
#print axioms NatWitness.answers
#print axioms NatWitness.stops
