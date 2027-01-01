/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- One step of the kernel: Machine mode, PMP off. -/
import Restricted.KernelOps
import Restricted.KernelBoot
import Restricted.WayProg
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval xset xregs)

theorem xpresent_xset {m : Proven.Regs} {rd : Fin 32} {v} (h : Proven.xpresent m) :
    Proven.xpresent (xset m rd v) := by
  intro r hr
  unfold Proven.xset
  split <;> first | exact h r hr | simp [Std.ExtDHashMap.contains_insert, h r hr]

/-- the kernel's state between instructions -/
structure Own (s : St) : Prop where
  mach : ∃ m, Mach s m
  off : ∃ c, s.regs.get? .pmpcfg_n = some c ∧ ∀ i < 64, c[i]! = 0#8
  pa : ∃ p, s.regs.get? .pmpaddr_n = some p
  npc : ∃ v, s.regs.get? .nextPC = some v

theorem Own.free {s : St} (h : Own s) (a : BitVec 64) (w : Nat) (acc : MemoryAccessType mem_payload)
    (hw : w < 2 ^ 64) : PmpFree s a w acc := by
  obtain ⟨c, hc, z⟩ := h.off
  obtain ⟨p, hp⟩ := h.pa
  exact free_off s c p hc hp (fun i hi => z i (by omega)) a w acc

/-- `t` is `s` after one instruction: the counter, the registers, the memory; nothing else.
`but`: one more register that may differ (the default, PC, adds none) -/
structure After (s t : St) (pc' : BitVec 64) (x : Fin 32 → BitVec 64) (mem : Bytes)
    (but : Register := .PC) : Prop where
  pc : t.regs.get? .PC = some pc'
  x : ∀ i, xval t.regs i = x i
  mem : t.mem = mem
  frame : ∀ r, r ∉ xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
    r ≠ but → t.regs.get? r = s.regs.get? r
  own : Own t

theorem one {s t : St} {m : BitVec 64} {pc n : BitVec 64} {w : BitVec 32} {i : instruction}
    (own : Own s) (h : Mach s m) (c : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (but : Register) (bx : but = .PC ∨ but = .mtvec ∨ but = .mcause ∨ but = .mtval)
    (frame : ∀ r, r ∉ xregs → r ≠ .nextPC → r ≠ but → t.regs.get? r = (next s pc).regs.get? r)
    (hn : t.regs.get? .nextPC = some n) (present : Proven.xpresent t.regs) :
    ∃ t', try_step 0 false s = .ok false t' ∧ After s t' n (xval t.regs) t.mem but ∧
      (∀ r, r ≠ .PC → r ≠ .minstret → t'.regs.get? r = t.regs.get? r) ∧
      ∀ c, s.regs.get? .minstret = some c → t'.regs.get? .minstret = some (c + 1) := by
  have notb : ∀ q : Register, q ≠ .PC → q ≠ .mtvec ∧ q ≠ .mcause ∧ q ≠ .mtval → q ≠ but :=
    fun q h1 h2 => by
      rcases bx with e | e | e | e <;> rw [e]
      · exact h1
      · exact h2.1
      · exact h2.2.1
      · exact h2.2.2
  have keep : ∀ r, r ∉ xregs → r ≠ .nextPC → r ≠ .minstret_increment → r ≠ but →
      t.regs.get? r = s.regs.get? r := fun r h1 h2 h3 h4 => by
    rw [frame r h1 h2 h4]
    unfold next
    rw [show ∀ (m : Proven.Regs), (m.insert .nextPC (BitVec.addInt pc 4)).get? r = m.get? r from
      fun m => get_put m _ _ _ (fun e => h2 e.symm)]
    exact get_put _ _ _ _ (fun e => h3 e.symm)
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) :=
    (keep _ (by decide) (by decide) (by decide) (notb _ (by decide) (by decide))).trans h.hart
  obtain ⟨r, hr⟩ := h.minstret
  have hm : t.regs.get? .minstret = some r := (keep _ (by decide) (by decide) (by decide) (notb _ (by decide) (by decide))).trans hr
  have hi : t.regs.get? .minstret_increment = some true := by
    rw [frame _ (by decide) (by decide) (notb _ (by decide) (by decide))]
    unfold next
    simp [Std.ExtDHashMap.get?_insert]
  have st := step_way h c hpc decode plain exec hh hn hm hi
  refine ⟨_, st, ?_, fun q h1 h2 => by
    show ((t.regs.insert .PC n).insert .minstret (r + 1)).get? q = _
    rw [get_put _ _ _ _ (fun e => h2 e.symm), get_put _ _ _ _ (fun e => h1 e.symm)],
    fun c hc => by
      cases hr.symm.trans hc
      show ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .minstret = _
      simp [Std.ExtDHashMap.get?_insert]⟩
  have fr : ∀ q, q ∉ xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret → q ≠ .minstret_increment →
      q ≠ but → ((t.regs.insert .PC n).insert .minstret (r + 1)).get? q = s.regs.get? q :=
    fun q h1 h2 h3 h4 h5 h6 => by
      rw [get_put _ _ _ _ (fun e => h4 e.symm), get_put _ _ _ _ (fun e => h2 e.symm)]
      exact keep q h1 h3 h5 h6
  have f := fun q (a : q ∉ xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment ∧ q ≠ .mtvec ∧ q ≠ .mcause ∧ q ≠ .mtval) =>
    fr q a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (notb q a.2.1 a.2.2.2.2.2)
  refine ⟨?_, fun j => ?_, rfl, fr, ?_⟩
  · show ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .PC = some n
    rw [get_put _ _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert]
  · show xval ((t.regs.insert .PC n).insert .minstret (r + 1)) j = xval t.regs j
    rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide)]
  have npc : ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .nextPC = some n := by
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact hn
  have mi : ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .minstret = some (r + 1) := by
    simp [Std.ExtDHashMap.get?_insert]
  have xs : Proven.xpresent ((t.regs.insert .PC n).insert .minstret (r + 1)) :=
    Proven.xpresent_insert (Proven.xpresent_insert present)
  refine ⟨⟨m, ?_⟩, ?_, ?_, ⟨n, npc⟩⟩
  · exact
      { priv := (f .cur_privilege (by decide)).trans h.priv
        hart := (f .hart_state (by decide)).trans h.hart
        misa := (f .misa (by decide)).trans h.misa
        mstatus := (f .mstatus (by decide)).trans h.mstatus
        mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
        mcountinhibit := (f .mcountinhibit (by decide)).trans h.mcountinhibit
        minstretcfg := (f .minstretcfg (by decide)).trans h.minstretcfg
        minstret := ⟨_, mi⟩
        mideleg := still (f .mideleg (by decide)) h.mideleg
        mip := still (f .mip (by decide)) h.mip
        mie := still (f .mie (by decide)) h.mie
        sig_meip := still (f .sig_meip (by decide)) h.sig_meip
        sig_seip := still (f .sig_seip (by decide)) h.sig_seip
        elp := (f .elp (by decide)).trans h.elp
        mseccfg := (f .mseccfg (by decide)).trans h.mseccfg
        htif := (f .htif_tohost_base (by decide)).trans h.htif
        pma := (f .pma_regions (by decide)).trans h.pma
        xs := xs }
  · obtain ⟨c0, hc, z⟩ := own.off
    exact ⟨c0, (f .pmpcfg_n (by decide)).trans hc, z⟩
  · exact still (f .pmpaddr_n (by decide)) own.pa

theorem next_x (s : St) (pc : BitVec 64) (j : Fin 32) : xval (next s pc).regs j = xval s.regs j := by
  unfold next
  rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide)]
theorem next_xs {s : St} (h : Proven.xpresent s.regs) (pc : BitVec 64) :
    Proven.xpresent (next s pc).regs := Proven.xpresent_insert (Proven.xpresent_insert h)
theorem next_npc (s : St) (pc : BitVec 64) :
    (next s pc).regs.get? .nextPC = some (BitVec.addInt pc 4) := by
  unfold next; simp [Std.ExtDHashMap.get?_insert]

/-- `x` with register `rd` set (register 0 stays 0) -/
def set (x : Fin 32 → BitVec 64) (rd : Fin 32) (v : BitVec 64) : Fin 32 → BitVec 64 :=
  fun j => if j = rd ∧ j ≠ 0 then v else x j

theorem mach_next {s : St} {m} (h : Mach s m) (pc : BitVec 64) : Mach (next s pc) m := by
  have g : ∀ q : Register, q ≠ .minstret_increment → q ≠ .nextPC →
      (next s pc).regs.get? q = s.regs.get? q := fun q h1 h2 => by
    unfold next
    rw [show ∀ (r : Proven.Regs), (r.insert .nextPC (BitVec.addInt pc 4)).get? q = r.get? q from
      fun r => get_put r _ _ _ (fun e => h2 e.symm)]
    exact get_put _ _ _ _ (fun e => h1 e.symm)
  exact
    { priv := (g _ (by decide) (by decide)).trans h.priv
      hart := (g _ (by decide) (by decide)).trans h.hart
      misa := (g _ (by decide) (by decide)).trans h.misa
      mstatus := (g _ (by decide) (by decide)).trans h.mstatus
      mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
      mcountinhibit := (g _ (by decide) (by decide)).trans h.mcountinhibit
      minstretcfg := (g _ (by decide) (by decide)).trans h.minstretcfg
      minstret := still (g _ (by decide) (by decide)) h.minstret
      mideleg := still (g _ (by decide) (by decide)) h.mideleg
      mip := still (g _ (by decide) (by decide)) h.mip
      mie := still (g _ (by decide) (by decide)) h.mie
      sig_meip := still (g _ (by decide) (by decide)) h.sig_meip
      sig_seip := still (g _ (by decide) (by decide)) h.sig_seip
      elp := (g _ (by decide) (by decide)).trans h.elp
      mseccfg := (g _ (by decide) (by decide)).trans h.mseccfg
      htif := (g _ (by decide) (by decide)).trans h.htif
      pma := (g _ (by decide) (by decide)).trans h.pma
      xs := next_xs h.xs pc }

/- Where an instruction is: at `pc`, decoding to `i` wherever the machine is in order. -/
structure At (s : St) (pc : BitVec 64) (w : BitVec 32) (i : instruction) : Prop where
  here : s.regs.get? .PC = some pc
  code : Code s pc w
  decode : ∀ m u, Mach u m → ext_decode w u = .ok i u
  plain : is_lpad_instruction i = false

/-- an instruction that writes one register -/
theorem step_reg {s : St} {pc w i} (own : Own s) (a : At s pc w i) (rd : Fin 32) (v : BitVec 64)
    (exec : ∀ u m, Mach u m → u = next s pc →
      execute i u = .ok (.Retire_Success ()) { u with regs := xset u.regs rd v }) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (set (xval s.regs) rd v) s.mem := by
  obtain ⟨m, h⟩ := own.mach
  have hu := mach_next h pc
  obtain ⟨t, st, af, same, count⟩ := one own h a.code a.here (a.decode m) a.plain (exec _ m hu rfl)
    (n := BitVec.addInt pc 4) .PC (.inl rfl) (fun r hr _ _ => get_xset _ _ _ _ hr)
    (by show (xset (next s pc).regs rd v).get? .nextPC = _
        rw [get_xset _ _ _ _ (by decide)]; exact next_npc s pc)
    (xpresent_xset (next_xs h.xs pc))
  refine ⟨t, st, af.pc, fun j => ?_, af.mem, af.frame, af.own⟩
  rw [af.x j]
  show xval (xset (next s pc).regs rd v) j = _
  rw [Proven.xval_xset, next_x]
  rfl

/-- an instruction that only changes memory -/
theorem step_mem {s : St} {pc w i} (own : Own s) (a : At s pc w i) (mem : Bytes)
    (exec : ∀ u m, Mach u m → u = next s pc →
      execute i u = .ok (.Retire_Success ()) { u with mem := mem }) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (xval s.regs) mem := by
  obtain ⟨m, h⟩ := own.mach
  have hu := mach_next h pc
  obtain ⟨t, st, af, same, count⟩ := one own h a.code a.here (a.decode m) a.plain (exec _ m hu rfl)
    (n := BitVec.addInt pc 4) .PC (.inl rfl) (fun _ _ _ _ => rfl) (next_npc s pc) (next_xs h.xs pc)
  exact ⟨t, st, af.pc, fun j => (af.x j).trans (next_x s pc j), af.mem, af.frame, af.own⟩

/-- an instruction that sets where to go on, and may write the register `rd` -/
theorem step_jump_count {s : St} {pc w i} (own : Own s) (a : At s pc w i) (to_ : BitVec 64) (rd : Fin 32)
    (v : BitVec 64) (exec : ∀ u m, Mach u m → u = next s pc →
      execute i u = .ok (.Retire_Success ()) { u with regs := xset (u.regs.insert .nextPC to_) rd v }) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t to_ (set (xval s.regs) rd v) s.mem ∧
      ∀ c, s.regs.get? .minstret = some c → t.regs.get? .minstret = some (c + 1) := by
  obtain ⟨m, h⟩ := own.mach
  have hu := mach_next h pc
  obtain ⟨t, st, af, same, count⟩ := one own h a.code a.here (a.decode m) a.plain (exec _ m hu rfl)
    (n := to_) .PC (.inl rfl) (fun r hr hn _ => by
      show (xset ((next s pc).regs.insert .nextPC to_) rd v).get? r = _
      rw [get_xset _ _ _ _ hr]
      exact get_put _ _ _ _ (fun e => hn e.symm))
    (by show (xset ((next s pc).regs.insert .nextPC to_) rd v).get? .nextPC = _
        rw [get_xset _ _ _ _ (by decide)]; simp [Std.ExtDHashMap.get?_insert])
    (xpresent_xset (Proven.xpresent_insert (next_xs h.xs pc)))
  refine ⟨t, st, ⟨af.pc, fun j => ?_, af.mem, af.frame, af.own⟩, count⟩
  rw [af.x j]
  show xval (xset ((next s pc).regs.insert .nextPC to_) rd v) j = _
  rw [Proven.xval_xset, Proven.xval_insert_other (by decide), next_x]
  rfl

theorem step_jump {s : St} {pc w i} (own : Own s) (a : At s pc w i) (to_ : BitVec 64) (rd : Fin 32)
    (v : BitVec 64) (exec : ∀ u m, Mach u m → u = next s pc →
      execute i u = .ok (.Retire_Success ()) { u with regs := xset (u.regs.insert .nextPC to_) rd v }) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t to_ (set (xval s.regs) rd v) s.mem := by
  obtain ⟨t, st, af, _⟩ := step_jump_count own a to_ rd v exec
  exact ⟨t, st, af⟩

/-- `csrw mtvec` -/
theorem step_mtvec {s : St} {pc w i} (own : Own s) (a : At s pc w i) (v : BitVec 64)
    (exec : ∀ u m, Mach u m → u = next s pc → (∃ o, u.regs.get? .mtvec = some o) →
      execute i u = .ok (.Retire_Success ()) { u with regs := u.regs.insert .mtvec v })
    (old : ∃ o, s.regs.get? .mtvec = some o) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (xval s.regs) s.mem .mtvec ∧
      t.regs.get? .mtvec = some v := by
  obtain ⟨m, h⟩ := own.mach
  have hu := mach_next h pc
  have old' : ∃ o, (next s pc).regs.get? .mtvec = some o := by
    obtain ⟨o, e⟩ := old
    refine ⟨o, ?_⟩
    unfold next
    rw [show ∀ (r : Proven.Regs), (r.insert .nextPC (BitVec.addInt pc 4)).get? .mtvec =
      r.get? .mtvec from fun r => get_put r _ _ _ (by decide)]
    exact (get_put _ _ _ _ (by decide)).trans e
  obtain ⟨t, st, af, same, count⟩ := one own h a.code a.here (a.decode m) a.plain (exec _ m hu rfl old')
    (n := BitVec.addInt pc 4) .mtvec (.inr (.inl rfl))
    (fun r _ _ hm => get_put _ _ _ _ (fun e => hm e.symm))
    (by show ((next s pc).regs.insert .mtvec v).get? .nextPC = _
        rw [get_put _ _ _ _ (by decide)]; exact next_npc s pc)
    (Proven.xpresent_insert (next_xs h.xs pc))
  refine ⟨t, st, ⟨af.pc, fun j => (af.x j).trans ?_, af.mem, af.frame, af.own⟩, ?_⟩
  · show xval ((next s pc).regs.insert .mtvec v) j = _
    rw [Proven.xval_insert_other (by decide), next_x]
  · rw [same .mtvec (by decide) (by decide)]
    show ((next s pc).regs.insert .mtvec v).get? .mtvec = some v
    simp [Std.ExtDHashMap.get?_insert]

theorem one_ms {s t : St} {m m' : BitVec 64} {pc n : BitVec 64} {w : BitVec 32} {i : instruction}
    (own : Own s) (h : Mach s m) (c : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (mie : _get_Mstatus_MIE m' = 0#1) (mprv : _get_Mstatus_MPRV m' = 0#1)
    (sxl : _get_Mstatus_SXL m' = 2#2) (new : t.regs.get? .mstatus = some m')
    (frame : ∀ r, r ∉ xregs → r ≠ .nextPC → r ≠ .mstatus → t.regs.get? r = (next s pc).regs.get? r)
    (hn : t.regs.get? .nextPC = some n) (present : Proven.xpresent t.regs) :
    ∃ t', try_step 0 false s = .ok false t' ∧ After s t' n (xval t.regs) t.mem .mstatus ∧
      ∀ r, r ≠ .PC → r ≠ .minstret → t'.regs.get? r = t.regs.get? r := by
  have keep : ∀ r, r ∉ xregs → r ≠ .nextPC → r ≠ .minstret_increment → r ≠ .mstatus →
      t.regs.get? r = s.regs.get? r := fun r h1 h2 h3 h4 => by
    rw [frame r h1 h2 h4]
    unfold next
    rw [show ∀ (m : Proven.Regs), (m.insert .nextPC (BitVec.addInt pc 4)).get? r = m.get? r from
      fun m => get_put m _ _ _ (fun e => h2 e.symm)]
    exact get_put _ _ _ _ (fun e => h3 e.symm)
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans h.hart
  obtain ⟨r, hr⟩ := h.minstret
  have hm : t.regs.get? .minstret = some r := (keep _ (by decide) (by decide) (by decide) (by decide)).trans hr
  have hi : t.regs.get? .minstret_increment = some true := by
    rw [frame _ (by decide) (by decide) (by decide)]
    unfold next
    simp [Std.ExtDHashMap.get?_insert]
  have st := step_way h c hpc decode plain exec hh hn hm hi
  refine ⟨_, st, ?_, fun q h1 h2 => by
    show ((t.regs.insert .PC n).insert .minstret (r + 1)).get? q = _
    rw [get_put _ _ _ _ (fun e => h2 e.symm), get_put _ _ _ _ (fun e => h1 e.symm)]⟩
  have fr : ∀ q, q ∉ xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret → q ≠ .minstret_increment →
      q ≠ .mstatus → ((t.regs.insert .PC n).insert .minstret (r + 1)).get? q = s.regs.get? q :=
    fun q h1 h2 h3 h4 h5 h6 => by
      rw [get_put _ _ _ _ (fun e => h4 e.symm), get_put _ _ _ _ (fun e => h2 e.symm)]
      exact keep q h1 h3 h5 h6
  have f := fun q (a : q ∉ xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment ∧ q ≠ .mstatus) =>
    fr q a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
  refine ⟨?_, fun j => ?_, rfl, fr, ?_⟩
  · show ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .PC = some n
    rw [get_put _ _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert]
  · show xval ((t.regs.insert .PC n).insert .minstret (r + 1)) j = xval t.regs j
    rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide)]
  have npc : ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .nextPC = some n := by
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact hn
  have mi : ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .minstret = some (r + 1) := by
    simp [Std.ExtDHashMap.get?_insert]
  have xs : Proven.xpresent ((t.regs.insert .PC n).insert .minstret (r + 1)) :=
    Proven.xpresent_insert (Proven.xpresent_insert present)
  have ms : ((t.regs.insert .PC n).insert .minstret (r + 1)).get? .mstatus = some m' := by
    rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact new
  refine ⟨⟨m', ?_⟩, ?_, ?_, ⟨n, npc⟩⟩
  · exact
      { priv := (f .cur_privilege (by decide)).trans h.priv
        hart := (f .hart_state (by decide)).trans h.hart
        misa := (f .misa (by decide)).trans h.misa
        mstatus := ms
        mie0 := mie, mprv := mprv, sxl := sxl
        mcountinhibit := (f .mcountinhibit (by decide)).trans h.mcountinhibit
        minstretcfg := (f .minstretcfg (by decide)).trans h.minstretcfg
        minstret := ⟨_, mi⟩
        mideleg := still (f .mideleg (by decide)) h.mideleg
        mip := still (f .mip (by decide)) h.mip
        mie := still (f .mie (by decide)) h.mie
        sig_meip := still (f .sig_meip (by decide)) h.sig_meip
        sig_seip := still (f .sig_seip (by decide)) h.sig_seip
        elp := (f .elp (by decide)).trans h.elp
        mseccfg := (f .mseccfg (by decide)).trans h.mseccfg
        htif := (f .htif_tohost_base (by decide)).trans h.htif
        pma := (f .pma_regions (by decide)).trans h.pma
        xs := xs }
  · obtain ⟨c0, hc, z⟩ := own.off
    exact ⟨c0, (f .pmpcfg_n (by decide)).trans hc, z⟩
  · exact still (f .pmpaddr_n (by decide)) own.pa

theorem one_mi {s t : St} {m : BitVec 64} {pc n : BitVec 64} {w : BitVec 32} {i : instruction}
    (own : Own s) (h : Mach s m) (c : Code s pc w) (hpc : s.regs.get? .PC = some pc)
    (decode : ∀ u, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (exec : execute i (next s pc) = .ok (.Retire_Success ()) t)
    (new : t.regs.get? .minstret = some 0#64) (off : t.regs.get? .minstret_increment = some false)
    (frame : ∀ r, r ∉ xregs → r ≠ .nextPC → r ≠ .minstret_increment → r ≠ .minstret →
      t.regs.get? r = (next s pc).regs.get? r)
    (hn : t.regs.get? .nextPC = some n) (present : Proven.xpresent t.regs) :
    ∃ t', try_step 0 false s = .ok false t' ∧ After s t' n (xval t.regs) t.mem ∧
      t'.regs.get? .minstret = some 0#64 := by
  have keep : ∀ r, r ∉ xregs → r ≠ .nextPC → r ≠ .minstret_increment → r ≠ .minstret →
      t.regs.get? r = s.regs.get? r := fun r h1 h2 h3 h4 => by
    rw [frame r h1 h2 h3 h4]
    unfold next
    rw [show ∀ (m : Proven.Regs), (m.insert .nextPC (BitVec.addInt pc 4)).get? r = m.get? r from
      fun m => get_put m _ _ _ (fun e => h2 e.symm)]
    exact get_put _ _ _ _ (fun e => h3 e.symm)
  have hh : t.regs.get? .hart_state = some (.HART_ACTIVE ()) :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans h.hart
  have st := step_quiet h c hpc decode plain exec hh hn off
  refine ⟨_, st, ?_, by
    show (t.regs.insert .PC n).get? .minstret = _
    rw [get_put _ _ _ _ (by decide)]; exact new⟩
  have fr : ∀ q, q ∉ xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret → q ≠ .minstret_increment →
      q ≠ .minstret → (t.regs.insert .PC n).get? q = s.regs.get? q :=
    fun q h1 h2 h3 h4 h5 h6 => by
      rw [get_put _ _ _ _ (fun e => h2 e.symm)]
      exact keep q h1 h3 h5 h6
  have f := fun q (a : q ∉ xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment) =>
    fr q a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 a.2.2.2.1
  refine ⟨?_, fun j => ?_, rfl, fun q a b c d e _ => fr q a b c d e d, ?_⟩
  · show (t.regs.insert .PC n).get? .PC = some n
    simp [Std.ExtDHashMap.get?_insert]
  · show xval (t.regs.insert .PC n) j = xval t.regs j
    rw [Proven.xval_insert_other (by decide)]
  have npc : (t.regs.insert .PC n).get? .nextPC = some n := by
    rw [get_put _ _ _ _ (by decide)]; exact hn
  have mi : (t.regs.insert .PC n).get? .minstret = some 0#64 := by
    rw [get_put _ _ _ _ (by decide)]; exact new
  have xs : Proven.xpresent (t.regs.insert .PC n) :=
    Proven.xpresent_insert present
  refine ⟨⟨m, ?_⟩, ?_, ?_, ⟨n, npc⟩⟩
  · exact
      { priv := (f .cur_privilege (by decide)).trans h.priv
        hart := (f .hart_state (by decide)).trans h.hart
        misa := (f .misa (by decide)).trans h.misa
        mstatus := (f .mstatus (by decide)).trans h.mstatus
        mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
        mcountinhibit := (f .mcountinhibit (by decide)).trans h.mcountinhibit
        minstretcfg := (f .minstretcfg (by decide)).trans h.minstretcfg
        minstret := ⟨_, mi⟩
        mideleg := still (f .mideleg (by decide)) h.mideleg
        mip := still (f .mip (by decide)) h.mip
        mie := still (f .mie (by decide)) h.mie
        sig_meip := still (f .sig_meip (by decide)) h.sig_meip
        sig_seip := still (f .sig_seip (by decide)) h.sig_seip
        elp := (f .elp (by decide)).trans h.elp
        mseccfg := (f .mseccfg (by decide)).trans h.mseccfg
        htif := (f .htif_tohost_base (by decide)).trans h.htif
        pma := (f .pma_regions (by decide)).trans h.pma
        xs := xs }
  · obtain ⟨c0, hc, z⟩ := own.off
    exact ⟨c0, (f .pmpcfg_n (by decide)).trans hc, z⟩
  · exact still (f .pmpaddr_n (by decide)) own.pa

/-- `csrw minstret, zero` -/
theorem step_minstret {s : St} {pc w} (own : Own s) (a : At s pc w (csrw 0xB02#12 0#5)) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (xval s.regs) s.mem ∧
      t.regs.get? .minstret = some 0#64 := by
  obtain ⟨m, h⟩ := own.mach
  have hu := mach_next h pc
  have ex := exec_csrw_minstret hu
  let regs := ((next s pc).regs.insert .minstret 0#64).insert .minstret_increment false
  have new : regs.get? .minstret = some 0#64 := by
    show (((next s pc).regs.insert .minstret 0#64).insert .minstret_increment false).get? _ = _
    rw [get_put _ _ _ _ (by decide)]; simp [Std.ExtDHashMap.get?_insert]
  have off : regs.get? .minstret_increment = some false := by simp [regs, Std.ExtDHashMap.get?_insert]
  obtain ⟨t, st, af, zero⟩ := one_mi own h a.code a.here (a.decode m) a.plain ex new off
    (n := BitVec.addInt pc 4) (fun r _ _ h5 hm => by
      show regs.get? r = _
      rw [get_put _ _ _ _ (fun e => h5 e.symm)]
      exact get_put _ _ _ _ (fun e => hm e.symm))
    (by show regs.get? .nextPC = _
        rw [get_put _ _ _ _ (by decide), get_put _ _ _ _ (by decide)]; exact next_npc s pc)
    (Proven.xpresent_insert (Proven.xpresent_insert (next_xs h.xs pc)))
  refine ⟨t, st, ⟨af.pc, fun j => (af.x j).trans ?_, af.mem, af.frame, af.own⟩, zero⟩
  show xval regs j = _
  show xval (((next s pc).regs.insert .minstret 0#64).insert .minstret_increment false) j = _
  rw [Proven.xval_insert_other (by decide), Proven.xval_insert_other (by decide), next_x]

/-- `csrw mcause, zero` and `csrw mtval, zero` -/
theorem step_csr {s : St} {pc w} {csr : BitVec 12} (own : Own s) (a : At s pc w (csrw csr 0#5))
    (r : Register) (v : RegisterType r) (which : r = .mcause ∨ r = .mtval)
    (ex : ∀ u m, Mach u m → execute (csrw csr 0#5) u =
      .ok (.Retire_Success ()) { u with regs := u.regs.insert r v }) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (xval s.regs) s.mem r ∧
      t.regs.get? r = some v ∧
      ∀ c, s.regs.get? .minstret = some c → t.regs.get? .minstret = some (c + 1) := by
  obtain ⟨m, h⟩ := own.mach
  have hu := mach_next h pc
  have nx : r ∉ Proven.xregs ∧ r ≠ .nextPC ∧ r ≠ .PC ∧ r ≠ .minstret := by
    rcases which with e | e <;> subst e <;> decide
  obtain ⟨t, st, af, same, count⟩ := one own h a.code a.here (a.decode m) a.plain (ex _ _ hu)
    (n := BitVec.addInt pc 4) r (.inr (.inr which)) (fun q _ _ hm =>
      get_put _ _ _ _ (fun e => hm e.symm))
    (by show ((next s pc).regs.insert r v).get? .nextPC = _
        rw [get_put _ _ _ _ nx.2.1]; exact next_npc s pc)
    (Proven.xpresent_insert (next_xs h.xs pc))
  refine ⟨t, st, ⟨af.pc, fun j => (af.x j).trans ?_, af.mem, af.frame, af.own⟩, ?_, count⟩
  · show xval ((next s pc).regs.insert r v) j = _
    rw [Proven.xval_insert_other nx.1, next_x]
  · rw [same r nx.2.2.1 nx.2.2.2]
    show ((next s pc).regs.insert r v).get? r = some v
    simp [Std.ExtDHashMap.get?_insert]

/-- `csrw mstatus, zero` -/
theorem step_mstatus {s : St} {pc w} (own : Own s) (a : At s pc w (csrw 0x300#12 0#5)) {m}
    (h : Mach s m) :
    ∃ t, try_step 0 false s = .ok false t ∧
      After s t (BitVec.addInt pc 4) (xval s.regs) s.mem .mstatus ∧
      t.regs.get? .mstatus = some (m &&& keptMask) := by
  have hu := mach_next h pc
  obtain ⟨x, z, ex⟩ := exec_csrw_mstatus hu 0#5 (by rfl)
  have new : ((next s pc).regs.insert .mstatus x).get? .mstatus = some x := by
    simp [Std.ExtDHashMap.get?_insert]
  obtain ⟨t, st, af, same⟩ := one_ms own h a.code a.here (a.decode m) a.plain ex z.mie z.mprv
    (z.sxl.trans h.sxl) new (n := BitVec.addInt pc 4)
    (fun r _ _ hm => get_put _ _ _ _ (fun e => hm e.symm))
    (by show ((next s pc).regs.insert .mstatus x).get? .nextPC = _
        rw [get_put _ _ _ _ (by decide)]; exact next_npc s pc)
    (Proven.xpresent_insert (next_xs h.xs pc))
  refine ⟨t, st, ⟨af.pc, fun j => (af.x j).trans ?_, af.mem, af.frame, af.own⟩, ?_⟩
  · show xval ((next s pc).regs.insert .mstatus x) j = _
    rw [Proven.xval_insert_other (by decide), next_x]
  · rw [same .mstatus (by decide) (by decide), ← z.eq]; exact new

/-- an instruction word of the system, if the system's code is still in memory -/
theorem code_at {s : St} (own : Own s) (loaded : ∀ c ∈ image.code, s.mem[c.1]? = some c.2)
    (k : Nat) (hk : k < kernelText.length) (long : isRVC ((kernelText[k]).setWidth 16) = false) :
    Code s (BitVec.ofNat 64 (0x80000000 + 4 * k)) kernelText[k] := by
  have len : textBytes.length = 4 * kernelText.length := bytes4_length _
  have small := text_small
  have e : (BitVec.ofNat 64 (0x80000000 + 4 * k)).toNat = 0x80000000 + 4 * k := by
    rw [BitVec.toNat_ofNat]; omega
  have byte : ∀ i < 4, s.mem[0x80000000 + 4 * k + i]? = some ((kernelText[k]).extractLsb' (8 * i) 8) := by
    intro i hi
    have lt : 4 * k + i < textBytes.length := by omega
    have := loaded (0x80000000 + (4 * k + i), textBytes[4 * k + i]) (by
      exact List.mem_mapIdx.2 ⟨4 * k + i, lt, rfl⟩)
    have g := bytes4_get kernelText k i hk hi
    rw [show 0x80000000 + 4 * k + i = 0x80000000 + (4 * k + i) by omega, this]
    exact (List.getElem?_eq_getElem lt).symm.trans g
  exact
    { align := by rw [e]; omega
      low := by rw [e]; omega
      top := by rw [e]; omega
      b0 := by rw [e]; exact byte 0 (by decide)
      b1 := by rw [e]; exact byte 1 (by decide)
      b2 := by rw [e]; exact byte 2 (by decide)
      b3 := by rw [e]; exact byte 3 (by decide)
      pmp := own.free _ _ _ (by decide)
      long := long }

def Loaded (s : St) : Prop := ∀ c ∈ image.code, s.mem[c.1]? = some c.2

/-- the address of the `k`-th instruction word -/
def ip (k : Nat) : BitVec 64 := BitVec.ofNat 64 (0x80000000 + 4 * k)

/-- what is known of the kernel's state when the box has given it back -/
structure Trapped (u : Setup) (z : St) : Prop where
  own : Own z
  here : atM z (ip 27)
  s0 : xval z.regs 8 = at_P
  rep : ∃ a, Rep z a ∧ (∀ i < 64, a.cfg[i]! = 0#8) ∧
    _get_Mstatus_MPP (a.m &&& 18446744073709551607#64) ≠ 2#2 ∧
    a.m &&& keptMask = 0x0000000A00000000#64
  loaded : Loaded z
  input : ∃ p : List UInt64, p.length = 50 ∧ Holds z 0x80100000 (encode u p) ∧
    (p.getD 0 0).toNat % 2 = 0
  ram : Present z 0x80000000 0x82000000

end Restricted.Kernel
