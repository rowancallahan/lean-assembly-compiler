/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: running the port's monad, one step.
-/
import SEL4.Model.Failures

namespace SEL4

theorem bind_run {α β : Type} (m : Kernel α) (k : α → Kernel β) (s : KernelState) :
    (m >>= k) s = match m s with | .error e => .error e | .ok (a, s') => k a s' := by
  cases h : m s <;> simp [bind, StateT.bind, Except.bind, h]

theorem pure_run {α : Type} (a : α) (s : KernelState) : (pure a : Kernel α) s = .ok (a, s) := rfl

theorem lift_bind_run {f α β : Type} (m : Kernel α) (k : α → KernelF f β) (s : KernelState) :
    (withoutFailure m >>= k).run s = match m s with | .error e => .error e | .ok (a, s') => (k a).run s' := by
  cases h : m s <;> simp [withoutFailure, ExceptT.lift, ExceptT.run, ExceptT.mk, bind, ExceptT.bind, ExceptT.bindCont,
    StateT.bind, Except.bind, Functor.map, StateT.map, h, pure, Except.pure]

theorem bindF_run {f α β : Type} (m : KernelF f α) (k : α → KernelF f β) (s : KernelState) :
    (m >>= k).run s = match m.run s with
      | .error e => .error e
      | .ok (.error e, s') => .ok (.error e, s')
      | .ok (.ok a, s') => (k a).run s' := by
  show ((m.run >>= ExceptT.bindCont k : Kernel _)) s = _
  rw [bind_run]
  cases m.run s with
  | error e => rfl
  | ok q => rcases q with ⟨_ | _, _⟩ <;> rfl

theorem getObject_run {o : Obj} {α : Type} [PSpaceStorable o α] (ptr : PPtr o) (s : KernelState) :
    getObject ptr s = match loadObject o ptr.fromPPtr s.ksPSpace with
      | some a => .ok (a, s)
      | none => .error "getObject: no such object" := rfl

end SEL4
