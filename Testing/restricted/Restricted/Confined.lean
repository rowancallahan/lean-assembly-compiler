/- STATEMENT 3: one PMP region open, all else closed. -/
import Restricted.Instr
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

/- `Confined` speaks of the PMP registers only, so it holds in any state that has the same ones. -/

/-- The grain is 0 here: an address register reads as it is stored. -/
theorem read_addr (n : Nat) (s : St) (cfg : Vector (BitVec 8) 64) (adr : Vector (BitVec 64) 64)
    (c : s.regs.get? .pmpcfg_n = some cfg) (a : s.regs.get? .pmpaddr_n = some adr) :
    pmpReadAddrReg n s = .ok adr[n]! s := by
  unfold pmpReadAddrReg
  have g2 : (sys_pmp_grain ≥b 2) = false := by decide
  have g1 : (sys_pmp_grain ≥b 1) = false := by decide
  simp only [bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.readReg, PreSail.readReg, get,
    getThe, MonadStateOf.get, EStateM.get, c, a, g1, g2, Bool.false_eq_true, ite_false]
  generalize BitVec.access _ 1 = m
  have : m = 0#1 ∨ m = 1#1 := by revert m; decide
  rcases this with rfl | rfl <;> rfl

theorem addr_same {n : Nat} {s s' : St} {v : BitVec 64}
    (c : s'.regs.get? .pmpcfg_n = s.regs.get? .pmpcfg_n)
    (a : s'.regs.get? .pmpaddr_n = s.regs.get? .pmpaddr_n)
    (h : pmpReadAddrReg n s' = .ok v s') : pmpReadAddrReg n s = .ok v s := by
  cases e1 : s.regs.get? .pmpcfg_n with
  | none =>
    unfold pmpReadAddrReg at h
    simp [bind, EStateM.bind, LeanRV64D.readReg, PreSail.readReg, get, getThe,
      MonadStateOf.get, EStateM.get, c, e1] at h
    cases h
  | some cfg =>
    cases e2 : s.regs.get? .pmpaddr_n with
    | none =>
      unfold pmpReadAddrReg at h
      simp [bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.readReg, PreSail.readReg, get,
        getThe, MonadStateOf.get, EStateM.get, c, a, e1, e2] at h
      cases h
    | some adr =>
      rw [read_addr n s' cfg adr (c.trans e1) (a.trans e2)] at h
      cases h
      exact read_addr n s cfg adr e1 e2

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
  intro i x w prev pa cfg hi64 hcfg hpa below hm g
  have below' : if i = 0 then prev = 0#64 else pmpReadAddrReg (i - 1) s = .ok prev s := by
    by_cases z : i = 0
    · rw [if_pos z] at below ⊢; exact below
    · rw [if_neg z] at below ⊢; exact addr_same c a below
  exact h i x w prev pa cfg hi64 (c ▸ hcfg) (addr_same c a hpa) below'
    (steady_match _ _ _ _ _ _ _ _ hm) g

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
  let sc : Scope := ⟨true, lo, hi, false, fun _ => rfl, false, fun h => by cases h⟩
  have hooks : @HooksOk sc := @HooksOk.of sc _ (fun _ => inferInstance) (fun h => by cases h) (fun h => by cases h)
  have start : @Start sc s :=
    @Start.mk sc s hu (fun _ => noMPRV) (fun _ _ c a => region.move c a) (fun h => by cases h) (fun h => by cases h)
  intro x out
  exact (@step_spec sc hooks n w b s s' start h).2.1.1 x ⟨rfl, out⟩

/- The hypotheses can be met: entry 0 opens the code page, entry 1 closes everything else
(`closedCfg`, `closedAdr`), and a store inside the page is done. -/

theorem closed_others : ∀ i < 64, i ≠ 0 → ¬ grants closedCfg[i]! := by
  unfold grants
  decide

theorem closed_confined (s : St) (c : s.regs.get? .pmpcfg_n = some closedCfg)
    (a : s.regs.get? .pmpaddr_n = some closedAdr) : Confined 0x80000000 0x80001000 s := by
  intro i x w prev pa cfg hi64 hcfg hpa _ hm g
  rw [c] at hcfg
  cases hcfg
  by_cases h0 : i = 0
  case neg => exact absurd g (closed_others i hi64 h0)
  subst h0
  have c0 : closedCfg[0]! = 0x1F#8 := by decide
  have a0 : closedAdr[0]! = 0x200001FF#64 := by decide
  have addr : pa = 0x200001FF#64 := by
    unfold pmpReadAddrReg at hpa
    simp only [bind, EStateM.bind, pure, EStateM.pure, LeanRV64D.readReg, PreSail.readReg, get,
      getThe, MonadStateOf.get, EStateM.get, c, a, c0, a0] at hpa
    have bit : BitVec.access (_get_Pmpcfg_ent_A 0x1F#8) 1 = 1#1 := by decide
    have grain : (sys_pmp_grain ≥b 2) = false := by decide
    simp only [bit, grain, Bool.false_eq_true, ite_false, EStateM.pure] at hpa
    cases hpa
    rfl
  subst addr
  have napot : pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A 0x1F#8)
      = PmpAddrMatchType.NAPOT := by rfl
  have from_ : (BitVec.toNatInt (0x200001FF#64 &&& ~~~(0x200001FF#64 ^^^
      BitVec.addInt (0x200001FF#64) 1)) * 4).toNat = 0x80000000 := by decide
  have to_ : ((BitVec.toNatInt (0x200001FF#64 &&& ~~~(0x200001FF#64 ^^^
      BitVec.addInt (0x200001FF#64) 1)) + BitVec.toNatInt (0x200001FF#64 ^^^
      BitVec.addInt (0x200001FF#64) 1) + 1) * 4).toNat = 0x80001000 := by decide
  unfold pmpMatchAddr at hm
  simp only [c0, napot, from_, to_, pure, EStateM.pure] at hm
  have nat : ∀ v : BitVec 64, (BitVec.toNatInt v).toNat = v.toNat := fun _ => rfl
  simp only [nat, EStateM.Result.ok.injEq, and_true] at hm
  unfold pmpRangeMatch at hm
  split at hm
  · cases hm
  split at hm
  case isFalse => cases hm
  case isTrue inside =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
    omega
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
  refine ⟨_, t, r.cur_privilege, region, run, ?_, byte,
    user_step_confined _ _ _ _ _ _ _ r.cur_privilege noMPRV region run⟩
  simp [machine, Std.ExtHashMap.getElem?_insert]

end Restricted
