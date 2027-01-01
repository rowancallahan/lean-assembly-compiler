/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The model's own `tick_clock` changes only `mtime`, `mcycle` and `mip`, so `Step.time` has it. -/
import Restricted.KernelPath
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted.Kernel

/-- `x` changes no register but the clock's three, and no memory -/
def Only {α} (x : SailM α) : Prop := ∀ s a t, x s = .ok a t →
  t.mem = s.mem ∧ ∀ r, r ≠ .mtime → r ≠ .mcycle → r ≠ .mip → t.regs.get? r = s.regs.get? r

theorem only_frozen {α} {x : SailM α} (h : Frozen x) : Only x := fun s a t e => by
  cases h s a t e; exact ⟨rfl, fun _ _ _ _ => rfl⟩

theorem only_bind {α β} {x : SailM α} {f : α → SailM β} (hx : Only x) (hf : ∀ a, Only (f a)) :
    Only (x >>= f) := fun s b u e => by
  change EStateM.bind x f s = _ at e
  unfold EStateM.bind at e
  split at e
  · rename_i a t h
    have p := hx s a t h
    have q := hf a t b u e
    exact ⟨q.1.trans p.1, fun r a b c => (q.2 r a b c).trans (p.2 r a b c)⟩
  · cases e

theorem only_write (r : Register) (v : RegisterType r) (which : r = .mtime ∨ r = .mcycle ∨ r = .mip) :
    Only (writeReg r v : SailM Unit) := fun s a t e => by
  cases e
  refine ⟨rfl, fun q a b c => ?_⟩
  show (s.regs.insert r v).get? q = _
  refine get_put _ _ _ _ (fun h => ?_)
  rcases which with w | w | w <;> rw [← h] at a b c <;> contradiction

theorem only_pure {α} (a : α) : Only (pure a : SailM α) := only_frozen (frozen_pure _)
theorem only_read (r : Register) : Only (readReg r : SailM _) := only_frozen (frozen_read _)

theorem only_and {x y : SailM Bool} (hx : Only x) (hy : Only y) : Only (andM x y) := by
  unfold andM
  refine only_bind hx (fun b => ?_)
  cases b
  · exact only_pure _
  · exact hy

set_option maxRecDepth 100000 in
theorem mip_name : csr_name_map_backwards "mip" = pure 0x344#12 := by rfl

theorem name_write (v : BitVec 64) : csr_name_write_callback "mip" v = pure () := by
  unfold csr_name_write_callback
  rw [mip_name]
  rfl

theorem sstc : currentlyEnabled extension.Ext_Sstc = pure (hartSupports extension.Ext_Sstc) := by
  conv => lhs; unfold currentlyEnabled

theorem only_ext (e : extension) (h : e = .Ext_Zicsr ∨ e = .Ext_S) : Only (currentlyEnabled e) := by
  have z : Only (currentlyEnabled .Ext_Zicsr) := by
    unfold currentlyEnabled
    exact only_pure _
  rcases h with rfl | rfl
  · exact z
  · unfold currentlyEnabled
    refine only_and (only_pure _) (only_bind (only_read _) (fun _ => only_and (only_pure _) z))

theorem only_pending : Only (external_interrupts_pending ()) := by
  unfold external_interrupts_pending
  repeat' first
    | exact only_pure _
    | exact only_read _
    | exact only_ext _ (.inr rfl)
    | refine only_and ?_ ?_
    | refine only_bind ?_ (fun _ => ?_)
    | split

theorem only_dispatch : Only (clint_dispatch false) := by
  unfold clint_dispatch read_mip
  simp only [name_write, sstc]
  repeat' first
    | exact only_pure _
    | exact only_read _
    | exact only_write _ _ (.inr (.inr rfl))
    | exact only_pending
    | refine only_and ?_ ?_
    | refine only_bind ?_ (fun _ => ?_)
    | split

theorem only_tick : Only (tick_clock ()) := by
  unfold tick_clock should_inc_mcycle
  repeat' first
    | exact only_dispatch
    | exact only_pure _
    | exact only_read _
    | exact only_write _ _ (.inr (.inl rfl))
    | exact only_write _ _ (.inl rfl)
    | refine only_and ?_ ?_
    | refine only_bind ?_ (fun _ => ?_)
    | split

/-- so one tick of the model is a case of `Step.time`: nothing else changes -/
theorem tick_is_time {s t : St} (h : tick_clock () s = .ok () t) :
    t.mem = s.mem ∧ ∀ r, r ≠ .mtime → r ≠ .mcycle → r ≠ .mip → t.regs.get? r = s.regs.get? r :=
  only_tick s () t h

end Restricted.Kernel
