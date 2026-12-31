/- Two runs of code that touches no memory: the trap, waking from a wait, the end of a step. -/
import Restricted.Prims
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- From every state, and every state that agrees with it, the runs end alike. -/
def P0 [Scope] {α} (x : SailM α) : Prop :=
  ∀ s t, Agree Scope.lo Scope.hi s t → Alike Scope.lo Scope.hi (x s) (x t)

variable [Scope]

theorem P0_pure {α} (a : α) : P0 (pure a : SailM α) := fun _ _ ag => ⟨rfl, ag⟩

theorem P0_throw {α} (e : Error exception) : P0 (throw e : SailM α) := fun _ _ ag => ⟨rfl, ag⟩

theorem P0_readReg (r : Register) : P0 (readReg r : SailM _) := by
  intro s t ag
  simp only [readReg, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, ← ag.regs]
  cases s.regs.get? r with
  | none => exact ⟨rfl, ag⟩
  | some v => exact ⟨rfl, ag⟩

theorem P0_writeReg (r : Register) (v : RegisterType r) : P0 (writeReg r v : SailM PUnit) :=
  fun _ _ ag => ⟨rfl, ag.insert r v⟩

theorem P0_bind {α β} {x : SailM α} {f : α → SailM β} (hx : P0 x) (hf : ∀ a, P0 (f a)) :
    P0 (x >>= f) := by
  intro s t ag
  have p := hx s t ag
  change Alike _ _ (EStateM.bind x f s) (EStateM.bind x f t)
  unfold EStateM.bind
  cases e1 : x s with
  | error er s1 =>
    rw [e1] at p
    cases e2 : x t with
    | error er2 t1 => rw [e2] at p; exact p
    | ok b t1 => rw [e2] at p; exact p.elim
  | ok a s1 =>
    rw [e1] at p
    cases e2 : x t with
    | error er2 t1 => rw [e2] at p; exact p.elim
    | ok b t1 =>
      rw [e2] at p
      obtain ⟨rfl, ag1⟩ := p
      exact hf a s1 t1 ag1

theorem P0_and {x y : SailM Bool} (hx : P0 x) (hy : P0 y) : P0 (x <&&> y) := by
  have e : (x <&&> y) = x >>= fun b => if b = true then y else pure b := by
    simp [andM, ToBool.toBool]
    congr 1
    funext b
    cases b <;> rfl
  rw [e]
  refine P0_bind hx (fun b => ?_)
  split
  · exact hy
  · exact P0_pure _

theorem P0_or {x y : SailM Bool} (hx : P0 x) (hy : P0 y) : P0 (x <||> y) := by
  have e : (x <||> y) = x >>= fun b => if b = true then pure b else y := by
    simp [orM, ToBool.toBool]
    congr 1
    funext b
    cases b <;> rfl
  rw [e]
  refine P0_bind hx (fun b => ?_)
  split
  · exact P0_pure _
  · exact hy

theorem P0_assert (p : Bool) (m : String) : P0 (sail_assert p m : SailM Unit) := by
  cases p
  · exact fun _ _ ag => ⟨rfl, ag⟩
  · exact P0_pure _

theorem P0_internal {α} (f : String) (l : Int) (m : String) :
    P0 (internal_error f l m : SailM α) := fun _ _ ag => ⟨rfl, ag⟩

/-- Walk down the code of a function that only reads and writes registers. -/
macro "p0_step" : tactic => `(tactic| first
  | exact P0_pure _
  | exact P0_readReg _
  | exact P0_writeReg _ _
  | exact P0_assert _ _
  | exact P0_internal _ _ _
  | exact P0_throw _
  | refine P0_bind ?_ (fun _ => ?_)
  | refine P0_and ?_ ?_
  | refine P0_or ?_ ?_
  | split
  | dsimp only)

macro "p0" : tactic => `(tactic| repeat' p0_step)

theorem p0_reset_elp : P0 (reset_elp ()) := by unfold reset_elp; p0

theorem p0_zicfilp (p : Privilege) : P0 (zicfilp_preserve_elp_on_trap p) := by
  unfold zicfilp_preserve_elp_on_trap
  p0
  all_goals exact p0_reset_elp

theorem p0_track (p : Privilege) (i : Bool) (c : BitVec 6) : P0 (track_trap p i c) := by
  unfold track_trap
  p0
  all_goals exact P0_pure _

theorem p0_vector (p : Privilege) (c : BitVec 64) : P0 (prepare_trap_vector p c) := by
  unfold prepare_trap_vector
  p0

theorem p0_zicsr : P0 (currentlyEnabled .Ext_Zicsr) := by
  unfold currentlyEnabled
  p0

theorem p0_ext_S : P0 (currentlyEnabled .Ext_S) := by
  unfold currentlyEnabled
  p0
  all_goals exact p0_zicsr

theorem p0_trap (p : Privilege) (c : TrapCause) (pc : BitVec 64) (i : Option (BitVec 64))
    (e : Option Unit) : P0 (trap_handler p c pc i e) := by
  unfold trap_handler
  p0
  all_goals first
    | exact p0_zicfilp _
    | exact p0_ext_S
    | exact p0_track _ _ _
    | exact p0_vector _ _
    | exact P0_pure _

theorem p0_delegatee (e : ExceptionType) (p : Privilege) : P0 (exception_delegatee e p) := by
  unfold exception_delegatee
  p0
  all_goals exact p0_ext_S

theorem p0_exception (p : Privilege) (e : sync_exception) (pc : BitVec 64) :
    P0 (exception_handler p e pc) := by
  unfold exception_handler
  p0
  all_goals first
    | exact p0_ext_S
    | exact p0_delegatee _ _
    | exact p0_trap _ _ _ _ _
    | exact P0_pure _

theorem p0_next (x : BitVec 64) : P0 (set_next_pc x) := by
  unfold set_next_pc
  p0

theorem p0_handle_exception (v : BitVec 64) (e : ExceptionType) : P0 (handle_exception v e) := by
  unfold handle_exception
  p0
  all_goals first
    | exact p0_ext_S
    | exact p0_exception _ _ _
    | exact p0_next _

theorem p0_handle_interrupt (i : InterruptType) (p : Privilege) : P0 (handle_interrupt i p) := by
  unfold handle_interrupt
  p0
  all_goals first
    | exact p0_ext_S
    | exact p0_trap _ _ _ _ _
    | exact p0_next _

end Restricted
