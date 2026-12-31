/- THE BOX: one stay of a program in User mode, on the pinned Sail RV64 model.

A program started as `BoxStart lo hi s` says, run until it first leaves User mode (a trap or an
interrupt), that leaving step included:

* CANNOT change a register that holds rights: the trap vectors (mtvec, stvec), delegation
  (medeleg, mideleg), address translation (satp), memory protection (pmpcfg, pmpaddr), and the
  rest of `rightsRegs`; in mstatus, anything but what the trap itself writes;
* CANNOT write a byte of memory outside `[lo, hi)`;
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
6. Not covered: stores to devices that the model keeps in registers (CLINT, HTIF).
   Lean's three axioms and the model's own (floating point and the like) are used.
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

/-- A whole stay in the box. Either all `n` steps stay in User mode, or step `k + 1` is the first
to leave. Read the four promises at `s'`, or at `v`, the state right after leaving. -/
theorem box_stay [QuietHooks] [QuietMemory] {lo hi n : Nat} [LocalHooks lo hi] {s s' : St}
    (box : BoxStart lo hi s) (run : Steps n s s') :
    (UserRun n s s' ∧
      Rights s s' ∧
      Outside lo hi s s' ∧
      (∀ t, Agree lo hi s t → ∃ t', UserRun n t t' ∧ Agree lo hi s' t')) ∨
    ∃ k j u v, k + 1 + j = n ∧ UserRun k s u ∧ StepTo u v ∧ Steps j v s' ∧
      Rights s v ∧
      TrapOf s v ∧
      Outside lo hi s v ∧
      (∀ t, Agree lo hi s t → ∃ u' v', UserRun k t u' ∧ StepTo u' v' ∧ Agree lo hi v v') := by
  obtain ⟨user, noMPRV, region, noSSE⟩ := box
  rcases many_steps user run with ⟨stay, rights⟩ | ⟨k, j, u, v, len, stay, rv, one, trap, after⟩
  · exact Or.inl ⟨stay, rights, (stay.confined noMPRV region).1,
      fun t ag => same_run stay t noMPRV region noSSE ag⟩
  · obtain ⟨out, mprv, reg⟩ := stay.confined noMPRV region
    have uu := stay.last
    have sse : ∀ x, u.regs.get? .senvcfg = some x → _get_SEnvcfg_SSE x = 0#1 :=
      fun x e => noSSE x ((stay.rights.regs _ (by simp [rightsRegs])).symm.trans e)
    obtain ⟨n1, w, b, e⟩ := one
    refine Or.inr ⟨k, j, u, v, len, stay, ⟨n1, w, b, e⟩, after, rv, trap, ?_, fun t ag => ?_⟩
    · intro x hx
      exact (user_step_confined lo hi n1 w b u v uu mprv reg e x hx).trans (out x hx)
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
    fun v e => ?_⟩, .cons ⟨_, _, _, run⟩ (.nil _)⟩
  all_goals
    first | rw [r.mstatus] at e | rw [r.senvcfg] at e
    cases e
    decide

end Restricted
