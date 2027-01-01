/- TRIAL, step 4: for the program PtUser.lean, a kernel-checked link from Lean's OWN defs (structures included) to nano.
`ev_m`: nano's table for the program (PtUserTable.lean) has, at every input, the value Lean's `m` has.
`emits`: nano's front end reads the nano text as exactly that table.
`pt_correct`: any correct nano compiler's code for the text finishes with `m input` in the output block. Its statement names no
table, no `emitXs`, no `Ev`, no translator and no set-theory model: only Lean's `m`, the text, `NoCap` and Spec/'s definitions. -/
import Nano.Expr.EntrySrc
import Nano.Expr.NatUse
import PtUser
import PtUserTable
open ExprSpec PtUserTable NanoMain Proven.Top Proven.Top.Alloc

namespace PtProof

abbrev P : Prog := progOf table

/-- a `Pt` as nano's value: a pair -/
def enc (p : Pt) : V := .p (.w p.x) (.w p.y)

theorem ev_Pt_x {env : List V} {as : List X} {p : Pt} (h : EvL P env as [enc p]) :
    Ev P env (apps (.c "Pt_x" []) as) (.w p.x) :=
  .call h rfl rfl (.cases (.bv rfl) (.bv rfl))

theorem ev_Pt_y {env : List V} {as : List X} {p : Pt} (h : EvL P env as [enc p]) :
    Ev P env (apps (.c "Pt_y" []) as) (.w p.y) :=
  .call h rfl rfl (.cases (.bv rfl) (.bv rfl))

theorem ev_bump {env : List V} {as : List X} {p : Pt} {k : UInt64} (h : EvL P env as [enc p, .w k]) :
    Ev P env (apps (.c "bump" []) as) (enc (bump p k)) :=
  .call h rfl rfl (.mk (.bin rfl (ev_Pt_y (p := p) (.cons (.bv rfl) .nil)) (.bv rfl)) (ev_Pt_y (p := p) (.cons (.bv rfl) .nil)))

theorem ev_walk {s : List UInt8} : ∀ (n : Nat) {env : List V} {as : List X} {i : UInt64} {p : Pt},
    EvL P env as [.n n, .l s, .w i, enc p] → Ev P env (apps (.c "walk" []) as) (enc (walk n s i p))
  | 0, _, _, _, _, h => .call h rfl rfl (.natZ (.bv rfl) (.bv rfl))
  | n + 1, _, _, _, _, h => .call h rfl rfl (.natS (.bv rfl)
      (ev_walk n (.cons (.bv rfl) (.cons (.bv rfl) (.cons (.bin rfl (.bv rfl) .litU)
        (.cons (ev_bump (.cons (.bv rfl) (.cons (.prim (.cons (.bv rfl) (.cons (.bv rfl) .nil)) rfl) .nil))) .nil))))))

/-- **nano's table for the program computes Lean's `m`**, for every input -/
theorem ev_m (s : List UInt8) : Ev P [.l s] mainX (.l (_root_.m s)) :=
  have arg {env : List V} {p : Pt} {i : Nat} (h : env[i]? = some (enc p)) : EvL P env [.bv i] [enc p] := .cons (.bv h) .nil
  .call (.cons (.bv rfl) .nil) rfl rfl
    (.lt (ev_walk _ (p := ⟨1, 2⟩) (.cons (.prim (.cons (.bv rfl) .nil) rfl) (.cons (.bv rfl) (.cons .litU (.cons (.mk .litU .litU) .nil)))))
      (.lt (.mk (ev_Pt_x (arg rfl)) (.bin rfl (ev_Pt_x (arg rfl)) .litU))
        (.prim (.cons (.prim (.cons .nil (.cons (ev_Pt_x (p := ⟨_, _⟩) (arg rfl)) .nil)) rfl)
          (.cons (ev_Pt_y (p := ⟨_, _⟩) (arg rfl)) .nil)) rfl)))

/-- the check the kernel runs -/
def reads (t : List UInt8) (o : List (String × X × X)) : Bool :=
  match emitXs t with | .ok o' => o' == o | .error _ => false

theorem reads_ok {t : List UInt8} {o : List (String × X × X)} (h : reads t o = true) : emitXs t = .ok o := by
  unfold reads at h
  split at h
  · rename_i he; rw [he, eq_of_beq h]
  · cases h

/-- **nano's front end reads the text as the table** (the kernel runs `emitXs`) -/
theorem emits : emitXs src = .ok table := reads_ok (by decide +kernel)

/-- **the companion theorem for this program**: every compiler with the owner's `CompileCorrect` that accepts the text gives
code that finishes with the value of LEAN'S OWN `m` -/
theorem pt_correct {machine : Machine} {compile : SrcC → Option CompiledA} (H : CompileCorrect machine compile)
    (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧ (UsesNat src = true → NoBig src input) ∧
      (StartCorrect machine startState call compiled.code input) ∧ (memoryNeeded compiled input ≤ call.workLength) ∧
      ((_root_.m input).length ≤ call.outputLength)) :
    ∃ finishState, Finishes machine startState call (_root_.m input) finishState :=
  entrySrc H emits h.1 (Nat.lt_of_le_of_lt h.2.2.2.1.inputSmall (by decide)) h.2.1 (noBig_of h.2.2.1) (ev_m input) h.2.2.2.1 h.2.2.2.2.2 h.2.2.2.2.1

end PtProof
#print axioms PtProof.ev_m
#print axioms PtProof.emits
#print axioms PtProof.pt_correct
