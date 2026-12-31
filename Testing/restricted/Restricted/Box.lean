/- THE BOX: one stay of a program in User mode, on the pinned Sail RV64 model.

A program started as `BoxStart lo hi s` says, run until it first leaves User mode (a trap or an
interrupt), that leaving step included:

* CANNOT change a register that holds rights: the trap vectors (mtvec, stvec), delegation
  (medeleg, mideleg), address translation (satp), memory protection (pmpcfg, pmpaddr), and the
  rest of `rightsRegs`; in mstatus, anything but what the trap itself writes;
* CANNOT write a byte of memory outside `[lo, hi)`;
* CANNOT set the timer, raise a software interrupt or end the machine: no device register
  (`devRegs`: CLINT, interrupt generator, HTIF) changes during the steps;
* CANNOT read one either: a second run from a state that differs only outside `[lo, hi)` does the
  same, value for value, trap for trap;
* CAN ONLY LEAVE to the address our trap vector gives;
* CAN do anything with its own registers and the bytes in `[lo, hi)`, make traps, and wait.

What has to be believed:
1. The model: the Sail RV64 model says what the processor does. Timing and caches are not in it.
2. `QuietHooks`: the four functions the model leaves undefined change no rights register.
3. `QuietMemory`: they write no memory.
4. `LocalHooks lo hi`: run from two states that agree, they end alike (so `get_16_random_bits`
   gives both the same, and none shows a byte outside).
5. Each step ends `.ok`. A step that ends in a model error is not a `Steps`; nothing is claimed
   about what the program could do there.
6. `QuietDevices`: the four functions write no device register.
7. The clock is not a step of the program: `mtime`, and the timer bit of `mip`, move when the
   platform ticks, which is outside `try_step`.
   Lean's three axioms and the model's own (floating point and the like) are used.

What whoever starts the program (the caller of `down` in box.S) owes, and no theorem here says:
* `fence.i` after writing the program;
* nothing left from another program in `[lo, hi)`: the box shows the program every byte of it;
* the timer is set if the program is to come back from a loop.

`SilentCancel`, used by the way into the box (`mret` gives up a reservation): giving up a
reservation changes nothing that the program or we can see. It is asked of `cancel_reservation` only.
-/
import Restricted.Reading
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/-- Everything asked of the state in which the program is started. -/
structure BoxStart (lo hi : Nat) (s : St) : Prop where
  /-- it runs in User mode -/
  user : s.regs.get? .cur_privilege = some .User
  /-- loads and stores are checked as User, not as mstatus.MPP -/
  noMPRV : ∀ m, s.regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1
  /-- every PMP entry that grants anything matches inside `[lo, hi)` only -/
  region : Confined lo hi s
  /-- no User shadow stack -/
  noSSE : ∀ v, s.regs.get? .senvcfg = some v → _get_SEnvcfg_SSE v = 0#1
  /-- `[lo, hi)` holds no device: CLINT, the interrupt generator, HTIF -/
  away : DevicesOutside lo hi s

/-- The device registers are as before. -/
def DevKept (s t : St) : Prop := ∀ r ∈ devRegs, t.regs.get? r = s.regs.get? r

/-- One step begun in User mode, trap or not, writes no device register, when the open region holds
no device. -/
theorem user_step_devices [QuietHooks] [QuietMemory] [QuietDevices] (lo hi n : Nat) (w b : Bool)
    (s s' : St) (hu : s.regs.get? .cur_privilege = some .User) (noMPRV : NoMPRV s)
    (region : Confined lo hi s) (away : DevicesOutside lo hi s) (h : try_step n w s = .ok b s') :
    DevKept s s' := by
  let sc : Scope := ⟨true, lo, hi, false, (fun h => by cases h), true, fun _ => rfl⟩
  have hooks : @HooksOk sc := @HooksOk.of sc _ (fun _ => inferInstance) (fun h => by cases h)
    (fun _ => inferInstance)
  have start : @Start sc s :=
    @Start.mk sc s hu (fun _ => noMPRV) (fun _ _ c a => region.move c a) (fun h => by cases h)
      (fun _ => away)
  exact (@step_spec sc hooks n w b s s' start h).2.1.2.1 rfl

theorem DevicesOutside.move {lo hi : Nat} {s t : St} (a : DevicesOutside lo hi s)
    (k : DevKept s t) : DevicesOutside lo hi t :=
  ⟨a.1, a.2.1, fun b hb => a.2.2 b ((k _ (by simp [devRegs])).symm.trans hb)⟩

/-- The same over User steps. -/
theorem UserRun.devices [QuietHooks] [QuietMemory] [QuietDevices] {lo hi n : Nat} {s t : St}
    (run : UserRun n s t) : NoMPRV s → Confined lo hi s → DevicesOutside lo hi s → DevKept s t := by
  induction run with
  | nil _ => exact fun _ _ _ _ _ => rfl
  | cons u one _ ih =>
    intro noMPRV region away r hr
    have keep := step_keeps u one noMPRV region
    obtain ⟨n, w, b, e⟩ := one
    have first := user_step_devices lo hi n w b _ _ u noMPRV region away e
    exact (ih keep.1 keep.2 (away.move first) r hr).trans (first r hr)

/-- A whole stay in the box. Either all `n` steps stay in User mode, or step `k + 1` is the first
to leave. Read the four promises at `s'`, or at `v`, the state right after leaving. -/
theorem box_stay [QuietHooks] [QuietMemory] [QuietDevices] {lo hi n : Nat} [LocalHooks lo hi] {s s' : St}
    (box : BoxStart lo hi s) (run : Steps n s s') :
    (UserRun n s s' ∧
      Rights s s' ∧
      Outside lo hi s s' ∧
      DevKept s s' ∧
      (∀ t, Agree lo hi s t → ∃ t', UserRun n t t' ∧ Agree lo hi s' t')) ∨
    ∃ k j u v, k + 1 + j = n ∧ UserRun k s u ∧ StepTo u v ∧ Steps j v s' ∧
      Rights s v ∧
      TrapOf s v ∧
      Outside lo hi s v ∧
      DevKept s v ∧
      (∀ t, Agree lo hi s t → ∃ u' v', UserRun k t u' ∧ StepTo u' v' ∧ Agree lo hi v v') := by
  obtain ⟨user, noMPRV, region, noSSE, away⟩ := box
  rcases many_steps user run with ⟨stay, rights⟩ | ⟨k, j, u, v, len, stay, rv, one, trap, after⟩
  · exact Or.inl ⟨stay, rights, (stay.confined noMPRV region).1,
      stay.devices noMPRV region away, fun t ag => same_run stay t noMPRV region noSSE ag⟩
  · obtain ⟨out, mprv, reg⟩ := stay.confined noMPRV region
    have uu := stay.last
    have sse : ∀ x, u.regs.get? .senvcfg = some x → _get_SEnvcfg_SSE x = 0#1 :=
      fun x e => noSSE x ((stay.rights.regs _ (by simp [rightsRegs])).symm.trans e)
    obtain ⟨n1, w, b, e⟩ := one
    refine Or.inr ⟨k, j, u, v, len, stay, ⟨n1, w, b, e⟩, after, rv, trap, ?_, ?_, fun t ag => ?_⟩
    · intro x hx
      exact (user_step_confined lo hi n1 w b u v uu mprv reg e x hx).trans (out x hx)
    · intro r hr
      have before := stay.devices noMPRV region away
      exact (user_step_devices lo hi n1 w b u v uu mprv reg (away.move before) e r hr).trans
        (before r hr)
    · obtain ⟨u', stay', ag'⟩ := same_run stay t noMPRV region noSSE ag
      have h := same_step lo hi u u' uu mprv reg sse ag' n1 w
      rw [e] at h
      cases et : try_step n1 w u' with
      | error er t1 => rw [et] at h; exact h.elim
      | ok b1 v' =>
        rw [et] at h
        obtain ⟨rfl, agv⟩ := h
        exact ⟨u', v', stay', ⟨n1, w, b, et⟩, agv⟩

/-- Not empty: a state that meets `BoxStart`, and from which a step (`ld`) is run. -/
theorem box_witness : ∃ s t, BoxStart 0x80000000 0x80001000 s ∧ Steps 1 s t := by
  have r := (page_ready closedCfg 0xFF813183#32).1
  obtain ⟨t, run, _⟩ := run_ld_inside _ r (page_inside _ _).1
  refine ⟨_, t, ⟨r.cur_privilege, fun m e => ?_, closed_confined _ r.pmpcfg_n r.pmpaddr_n,
    fun v e => ?_, ?_⟩, .cons ⟨_, _, _, run⟩ (.nil _)⟩
  case refine_3 =>
    refine ⟨.inr (by decide), .inr (by decide), fun b hb => ?_⟩
    rw [r.htif_tohost_base] at hb
    cases hb
  all_goals
    first | rw [r.mstatus] at e | rw [r.senvcfg] at e
    cases e
    decide

end Restricted
