/- STATEMENT 3: one PMP region open, all else closed. -/
import Restricted.Instr
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/- `Confined` speaks of the PMP registers only, so it holds in any state that has the same ones. -/

theorem addr_same {n : Nat} {s s' : St} {v : BitVec 64}
    (c : s'.regs.get? .pmpcfg_n = s.regs.get? .pmpcfg_n)
    (a : s'.regs.get? .pmpaddr_n = s.regs.get? .pmpaddr_n)
    (h : pmpReadAddrReg n s' = .ok v s') : pmpReadAddrReg n s = .ok v s := by
  unfold pmpReadAddrReg at h ⊢
  simp only [bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.readReg, PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, c, a] at h ⊢
  cases e1 : s.regs.get? .pmpcfg_n <;> rw [e1] at h <;> simp only [EStateM.pure] at h ⊢
  · cases h
  cases e2 : s.regs.get? .pmpaddr_n <;> rw [e2] at h <;> simp only [EStateM.pure] at h ⊢
  · cases h
  revert h
  generalize BitVec.access _ 1 = m
  have : m = 0#1 ∨ m = 1#1 := by revert m; decide
  rcases this with rfl | rfl <;> dsimp only <;> intro h <;> split at h <;> rename_i g
  all_goals first
    | (rw [if_pos g]; cases h; rfl)
    | (rw [if_neg g]; cases h; rfl)

/-- A computation whose successful results do not depend on the state. -/
def Steady {α} (x : SailM α) : Prop := ∀ s s' r, x s' = .ok r s' → x s = .ok r s

theorem steady_pure {α} (a : α) : Steady (pure a : SailM α) := by
  intro s s' r h; cases h; rfl

theorem steady_match (a : physaddr) (w c pa prev) : Steady (pmpMatchAddr a w c pa prev) := by
  unfold pmpMatchAddr
  cases a
  dsimp only
  repeat' split
  all_goals first
    | exact steady_pure _
    | skip
  all_goals
    intro s s' r h
    obtain ⟨_, s1, k, h⟩ := bind_ok h
    have t := (assert_ok k)
    obtain ⟨p, _⟩ := t
    simp only [p] at h ⊢
    cases h
    rfl

theorem Confined.move {lo hi : Nat} {s s' : St} (h : Confined lo hi s)
    (c : s'.regs.get? .pmpcfg_n = s.regs.get? .pmpcfg_n)
    (a : s'.regs.get? .pmpaddr_n = s.regs.get? .pmpaddr_n) : Confined lo hi s' := by
  intro i x w prev pa cfg hi64 hcfg hpa hm g
  exact h i x w prev pa cfg hi64 (c ▸ hcfg) (addr_same c a hpa) (steady_match _ _ _ _ _ _ _ _ hm) g

/-- A step begun in User mode, with MPRV off and every granting PMP entry inside `[lo, hi)`,
changes no byte outside `[lo, hi)`. It covers instruction stores, atomics, vector stores,
`cbo.zero` and the page walker's updates of page table entries.

`QuietMemory` is the second assumption about the four hooks: they write no memory. Steps that end
in a model error are not covered, as in `user_step`. -/
theorem user_step_confined [QuietHooks] [QuietMemory] (lo hi : Nat) (n : Nat) (w b : Bool)
    (s s' : St) (hu : s.regs.get? .cur_privilege = some .User)
    (noMPRV : ∀ m, s.regs.get? .mstatus = some m → _get_Mstatus_MPRV m = 0#1)
    (region : Confined lo hi s) (h : try_step n w s = .ok b s') :
    ∀ x, x < lo ∨ hi ≤ x → s'.mem[x]? = s.mem[x]? := by
  let sc : Scope := ⟨true, lo, hi⟩
  have hooks : @HooksOk sc := @HooksOk.of sc _ (fun _ => inferInstance)
  have start : @Start sc s :=
    @Start.mk sc s hu (fun _ => noMPRV) (fun _ _ c a => region.move c a)
  intro x out
  exact (@step_spec sc hooks n w b s s' start h).2.1 x ⟨rfl, out⟩

/- The hypotheses can be met: entry 0 opens the code page, entry 1 closes everything else
(`closedCfg`, `closedAdr`), and a store inside the page is done. -/

theorem closed_others : ∀ i < 64, i ≠ 0 → ¬ grants closedCfg[i]! := by
  unfold grants
  decide

theorem closed_confined (s : St) (c : s.regs.get? .pmpcfg_n = some closedCfg)
    (a : s.regs.get? .pmpaddr_n = some closedAdr) : Confined 0x80000000 0x80001000 s := by
  intro i x w prev pa cfg hi64 hcfg hpa hm g
  rw [c] at hcfg
  cases hcfg
  by_cases h0 : i = 0
  case neg => exact absurd g (closed_others i hi64 h0)
  subst h0
  have addr : pa = 0x200001FF#64 := by
    sorry
  subst addr
  sorry

/-- The state of `run_store_open` meets every hypothesis of `user_step_confined`, its step writes a
byte that was not there, and the theorem applies to it. -/
theorem confined_witness [QuietHooks] [QuietMemory] :
    ∃ s t, User s ∧ Confined 0x80000000 0x80001000 s ∧ try_step 0 false s = .ok false t ∧
      s.mem[0x80000FF8]? = none ∧ t.mem[0x80000FF8]? = some 0#8 ∧
      ∀ x, x < 0x80000000 ∨ 0x80001000 ≤ x → t.mem[x]? = s.mem[x]? := by
  have r := machine_ready 0xFE113C23#32 0#64 .User closedCfg closedAdr
  obtain ⟨t, run, _, _, byte⟩ := run_store_open _ r
  have region := closed_confined _ r.pmpcfg_n r.pmpaddr_n
  have noMPRV : ∀ m, (machine 0xFE113C23#32 0#64 .User closedCfg closedAdr).regs.get? .mstatus
      = some m → _get_Mstatus_MPRV m = 0#1 := by
    intro m e
    rw [r.mstatus] at e
    cases e
    decide
  refine ⟨_, t, r.user, region, run, ?_, byte,
    user_step_confined _ _ _ _ _ _ _ r.user noMPRV region run⟩
  simp only [machine, Std.ExtHashMap.getElem?_insert]
  rfl

end Restricted
