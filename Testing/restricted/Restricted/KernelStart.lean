/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- From the reset to the top of the loop. -/
import Restricted.KernelPath
import Restricted.KernelDec
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

theorem atk {s : St} (own : Own s) (loaded : Loaded s) (k : Nat) (here : s.regs.get? .PC = some (ip k))
    (w : BitVec 32) (hw : kernelText[k]? = some w) (i : instruction)
    (decode : ∀ u m, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (long : isRVC (w.setWidth 16) = false) : At s (ip k) w i := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 hw
  have c := code_at own loaded k hk (by rw [e]; exact long)
  rw [e] at c
  exact ⟨here, c, fun m u h => decode u m h, plain⟩

/-- one instruction of ours, then the rest -/
theorem adv_mark {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {x : Mc} {t : St}
    {p : BitVec 64} {b : Bool}
    (own : Own x.s) (here : x.s.regs.get? .PC = some p)
    (st : try_step 0 false x.s = .ok b t)
    (ne : p ≠ image.blkInit ∧ p ≠ image.blkIo ∧ p ≠ image.putn ∧ p ≠ image.run ∧ p ≠ image.panic ∧
      p ≠ image.stop ∧ p ≠ image.killed)
    (mark : atM x.s (ip 27) → Trapped u x.s)
    (disk : ∀ n, ¬ may u.write n → x.disk n = d0 n)
    (k : G { x with s := t })
    (known : Known p := by decide +kernel)
    (kn : p ∉ driverAt → ClockSteps.Known x.s := by known_now)
    (nb : ¬ InBoxText p := by decide +kernel) : G x := by
  have no : ∀ d, p ≠ d → ¬ atM x.s d := fun d n h => by
    have e : x.s.regs.get? .PC = some d := h.1
    rw [here] at e; exact n (Option.some.inj e)
  have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM x.s d := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact no _ ne.1
    · exact no _ ne.2.1
    · exact no _ ne.2.2.1
  have next : ∃ y, Step image v blocks x y := ⟨_, Step.cpu x t ⟨0, false, b, st⟩ nd x.round
    (fun h => absurd h (no _ ne.2.2.2.1)) (fun _ => rfl)⟩
  refine hG x ⟨disk, no _ ne.2.2.2.2.1, fun _ => next, mark⟩ (here_own own here known kn nb)
    (quiet_at here ⟨ne.2.2.2.1, ne.2.2.2.2.2.1, ne.2.2.2.2.2.2⟩) next (fun y h => ?_)
  obtain ⟨round, e, _, keeps⟩ := only_next own st nd h
  rw [keeps (no _ ne.2.2.2.1)] at e
  subst e
  exact k

/-- one instruction of ours, then the rest -/
theorem adv {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {x : Mc} {t : St}
    {p : BitVec 64} {b : Bool}
    (own : Own x.s) (here : x.s.regs.get? .PC = some p)
    (st : try_step 0 false x.s = .ok b t)
    (ne : p ≠ image.blkInit ∧ p ≠ image.blkIo ∧ p ≠ image.putn ∧ p ≠ image.run ∧ p ≠ image.panic ∧
      p ≠ ip 27 ∧ p ≠ image.stop ∧ p ≠ image.killed)
    (disk : ∀ n, ¬ may u.write n → x.disk n = d0 n)
    (k : G { x with s := t })
    (known : Known p := by decide +kernel)
    (kn : p ∉ driverAt → ClockSteps.Known x.s := by known_now)
    (nb : ¬ InBoxText p := by decide +kernel) : G x :=
  adv_mark hG own here st ⟨ne.1, ne.2.1, ne.2.2.1, ne.2.2.2.1, ne.2.2.2.2.1, ne.2.2.2.2.2.2⟩
    (not_back here ne.2.2.2.2.2.1) disk k known kn nb

theorem pc_plus (k : Nat) (h : k < 0x100000) : BitVec.addInt (ip k) 4 = ip (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have : (ip k).toNat = 0x80000000 + 4 * k := by unfold ip; rw [BitVec.toNat_ofNat]; omega
  have e : BitVec.addInt (ip k) 4 = ip k + 4#64 := by
    simp [BitVec.addInt, BitVec.ofInt]
  rw [e, BitVec.toNat_add, this]
  unfold ip; simp only [BitVec.toNat_ofNat]; omega

theorem set_same (x : Fin 32 → BitVec 64) (rd : Fin 32) (v : BitVec 64) (h : rd ≠ 0) :
    set x rd v rd = v := by simp [set, h]
theorem set_other (x : Fin 32 → BitVec 64) (rd j : Fin 32) (v : BitVec 64) (h : j ≠ rd) :
    set x rd v j = x j := by simp [set, h]

/-- the state when the start code calls the disk driver, and what is kept of the reset state -/
structure AtInit (s0 s : St) : Prop where
  own : Own s
  here : atM s image.blkInit
  mem : s.mem = s0.mem
  ra : xval s.regs 1 = ip 11
  mtvec : s.regs.get? .mtvec = some at_panic
  frame : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
    r ≠ .mtvec → s.regs.get? r = s0.regs.get? r

theorem next_pc (s : St) (pc : BitVec 64) : (next s pc).regs.get? .PC = s.regs.get? .PC := by
  unfold next
  rw [show ∀ (r : Proven.Regs), (r.insert .nextPC (BitVec.addInt pc 4)).get? .PC = r.get? .PC from
    fun r => get_put r _ _ _ (by decide)]
  exact get_put _ _ _ _ (by decide)

/-- a branch that is not taken -/
theorem step_untaken {s : St} {pc w} {i : BitVec 13} {r2 r1 : BitVec 5} {op : bop} (own : Own s)
    (a : At s pc w (.Make_instruction_B (.BTYPE (i, Restricted.reg r2, Restricted.reg r1, op))))
    (here : s.regs.get? .PC = some pc) (al : (pc + sign_extend (m := 64) i).toNat % 4 = 0)
    (no : taken op (xval s.regs r1.toFin) (xval s.regs r2.toFin) = false)
    (rdy : RdyK (.Make_instruction_B (.BTYPE (i, Restricted.reg r2, Restricted.reg r1, op))) s pc :=
      fun _ _ E t1 => ⟨E, .branch _ _ _ _ pc (by rw [next_pc]; exact here) al (.inr t1) (.inr t1), t1⟩) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (xval s.regs) s.mem :=
  step_mem own a s.mem (fun u m h e => by
    have hpc : u.regs.get? .PC = some pc := by rw [e, next_pc]; exact here
    have := exec_branch h i r2 r1 op pc hpc al
    have n : taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin) = false := by
      rw [e, next_x, next_x]; exact no
    rw [n] at this
    have m : { u with mem := s.mem } = u := by rw [e]; rfl
    rw [m]; simpa using this)
    rdy

/-- `Mach` does not speak of `menvcfg` -/
theorem mach_raw {s : St} {m : BitVec 64} (h : Mach (noMenv s) m) : Mach s m := by
  have back : ∀ (q : Register), Register.menvcfg ≠ q →
      (noMenv s).regs.get? q = s.regs.get? q := fun q n => get_put _ _ _ _ n
  have there : ∀ (q : Register), Register.menvcfg ≠ q →
      (∃ v, (noMenv s).regs.get? q = some v) → ∃ v, s.regs.get? q = some v :=
    fun q n ⟨v, e⟩ => ⟨v, (back q n).symm.trans e⟩
  exact
    { priv := (back _ (by decide)).symm.trans h.priv
      hart := (back _ (by decide)).symm.trans h.hart
      misa := h.misa.of (back _ (by decide)).symm
      mstatus := (back _ (by decide)).symm.trans h.mstatus
      mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
      mcountinhibit := (back _ (by decide)).symm.trans h.mcountinhibit
      minstretcfg := (back _ (by decide)).symm.trans h.minstretcfg
      minstret := there _ (by decide) h.minstret
      mideleg := there _ (by decide) h.mideleg
      mip := there _ (by decide) h.mip
      mie := there _ (by decide) h.mie
      sig_meip := there _ (by decide) h.sig_meip
      sig_seip := there _ (by decide) h.sig_seip
      elp := (back _ (by decide)).symm.trans h.elp
      mseccfg := (back _ (by decide)).symm.trans h.mseccfg
      htif := (back _ (by decide)).symm.trans h.htif
      pma := (back _ (by decide)).symm.trans h.pma
      xs := fun r hr => by
        have c := h.xs r hr
        have n : Register.menvcfg ≠ r := fun e => by subst e; revert hr; decide
        rw [Std.ExtDHashMap.contains_eq_isSome_get?] at c ⊢
        rwa [back _ n] at c }

/-- a boot state is in the order that the kernel's code needs; `menvcfg` plays no part -/
theorem boot_own {u program} {x : Mc} (b : BootFor MisaOk image u program x) :
    ∃ a, Rep (noMenv x.s) a ∧ Own x.s ∧ ∀ i < 64, a.cfg[i]! = 0#8 := by
  obtain ⟨a, r, cfg, _, _⟩ := b.machine
  have back := noMenv_get x.s
  obtain ⟨v, h⟩ := r.1.nextPC
  exact ⟨a, r, ⟨⟨a.m, mach_raw r.1.mach⟩, ⟨a.cfg, (back _ (by decide)).symm.trans r.1.cfg, cfg⟩,
    ⟨a.pa, (back _ (by decide)).symm.trans r.1.pa⟩, v, (back _ (by decide)).symm.trans h⟩, cfg⟩

/-- of a reset state, up to the call of the disk driver: ten instructions -/
theorem start_init_gen {v blocks u program} {x : Mc} (b : BootFor MisaOk image u program x)
    {G : Mc → Prop} (hG : Closed v blocks u x.disk G)
    (done_ : ∀ c, (fun c => AtInit (noMenv x.s) c.s ∧ c.disk = x.disk ∧ c.out = x.out ∧
      c.round = x.round) c → G c) :
    G x := by
  obtain ⟨a, r, own0, cfg⟩ := boot_own b
  have load0 : Loaded x.s := b.code
  have pc0 : x.s.regs.get? .PC = some (ip 0) := b.at_start
  -- 0: auipc t0, 0
  obtain ⟨s1, st1, a1⟩ := step_reg own0
    (atk own0 load0 0 pc0 0x00000297#32 (by decide +kernel) _ dec_00000297 rfl (by decide))
    5 (ip 0) (fun u m h e => by
      have hpc : u.regs.get? .PC = some (ip 0) := by rw [e, next_pc]; exact pc0
      have := exec_auipc h 0#20 5#5 (ip 0) hpc
      have v : ip 0 + sign_extend (m := 64) ((0#20 : BitVec 20) ++ (0#12 : BitVec 12)) = ip 0 := by
        decide +kernel
      rw [v] at this; exact this)
  refine adv hG own0 pc0 st1 (by decide +kernel) (fun _ _ => rfl) ?_
  have h1 : s1.regs.get? .PC = some (ip 1) := a1.pc.trans (by rw [pc_plus 0 (by decide)])
  have l1 : Loaded s1 := fun c hc => by rw [a1.mem]; exact load0 c hc
  -- 1: addi t0, t0, panic
  obtain ⟨s2, st2, a2⟩ := step_reg a1.own
    (atk a1.own l1 1 h1 0x1e428293#32 (by decide +kernel) _ dec_1e428293 rfl (by decide))
    5 at_panic (fun u m h e => by
      have v5 : xval u.regs 5 = ip 0 := by
        rw [e, next_x, a1.x 5, set_same _ _ _ (by decide)]
      have := exec_addi h 484#12 5#5 5#5
      have w : xval u.regs (5#5 : BitVec 5).toFin + sign_extend (m := 64) (484#12) = at_panic := by
        show xval u.regs 5 + _ = _
        rw [v5]; decide +kernel
      rw [w] at this; exact this)
  refine adv hG a1.own h1 st2 (by decide +kernel) (fun _ _ => rfl) ?_
  have h2 : s2.regs.get? .PC = some (ip 2) := a2.pc.trans (by rw [pc_plus 1 (by decide)])
  have l2 : Loaded s2 := fun c hc => by rw [a2.mem]; exact l1 c hc
  have x25 : xval s2.regs 5 = at_panic := (a2.x 5).trans (set_same _ _ _ (by decide))
  -- 2: csrw mtvec, t0
  obtain ⟨s3, st3, a3, tv⟩ := step_mtvec a2.own
    (atk a2.own l2 2 h2 0x30529073#32 (by decide +kernel) _ dec_30529073 rfl (by decide))
    at_panic (fun u m h e old => by
      have v5 : xval u.regs (5#5 : BitVec 5).toFin = at_panic := by
        show xval u.regs 5 = _
        rw [e, next_x]; exact x25
      have := exec_csrw_mtvec h 5#5 (by rw [v5]; decide +kernel) old
      rw [v5] at this; exact this)
    ⟨a.mtvec, (a2.frame _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((a1.frame _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((get_put x.s.regs .menvcfg .mtvec 0#64 (by decide)).symm.trans r.1.mtvec))⟩
    (rdy_mtvec 5#5 x25 (by decide +kernel) ⟨a.mtvec, (a2.frame _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ((a1.frame _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans ((get_put x.s.regs .menvcfg .mtvec 0#64 (by decide)).symm.trans r.1.mtvec))⟩)
  refine adv hG a2.own h2 st3 (by decide +kernel) (fun _ _ => rfl) ?_
  have h3 : s3.regs.get? .PC = some (ip 3) := a3.pc.trans (by rw [pc_plus 2 (by decide)])
  have l3 : Loaded s3 := fun c hc => by rw [a3.mem]; exact l2 c hc
  -- 3: csrr t0, mhartid
  have hart : s3.regs.get? .mhartid = some 0#64 :=
    (a3.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((a2.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((a1.frame _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans b.hart0))
  obtain ⟨s4, st4, a4⟩ := step_reg a3.own
    (atk a3.own l3 3 h3 0xf14022f3#32 (by decide +kernel) _ dec_f14022f3 rfl (by decide))
    5 0#64 (fun u m h e => by
      have hv : u.regs.get? .mhartid = some 0#64 := by
        rw [e]; unfold next
        simp only [Std.ExtDHashMap.get?_insert]
        simpa using hart
      exact exec_csrr_mhartid h 5#5 0#64 hv)
    (fun _ _ E t1 => ⟨E, .csrr_mhartid 5#5 0#64
    (by rw [next_reg _ _ _ (by decide) (by decide)]; exact hart), t1⟩)
  refine adv hG a3.own h3 st4 (by decide +kernel) (fun _ _ => rfl) ?_
  have h4 : s4.regs.get? .PC = some (ip 4) := a4.pc.trans (by rw [pc_plus 3 (by decide)])
  have l4 : Loaded s4 := fun c hc => by rw [a4.mem]; exact l3 c hc
  have z4 : xval s4.regs 5 = 0#64 := (a4.x 5).trans (set_same _ _ _ (by decide))
  -- 4: bne t0, zero, panic
  obtain ⟨s5, st5, a5⟩ := step_untaken a4.own
    (atk a4.own l4 4 h4 0x1c029a63#32 (by decide +kernel) _ dec_1c029a63 rfl (by decide))
    h4 (by decide +kernel) (by rw [show xval s4.regs (5#5 : BitVec 5).toFin = 0#64 from z4]; rfl)
  refine adv hG a4.own h4 st5 (by decide +kernel) (fun _ _ => rfl) ?_
  have h5 : s5.regs.get? .PC = some (ip 5) := a5.pc.trans (by rw [pc_plus 4 (by decide)])
  have l5 : Loaded s5 := fun c hc => by rw [a5.mem]; exact l4 c hc
  -- 5, 6: pmpcfg0
  have keep5 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s5.regs.get? q = x.s.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a5.frame q c1 c2 c3 c4 c5 c2).trans
      ((a4.frame q c1 c2 c3 c4 c5 c2).trans ((a3.frame q c1 c2 c3 c4 c5 c6).trans
        ((a2.frame q c1 c2 c3 c4 c5 c2).trans (a1.frame q c1 c2 c3 c4 c5 c2))))
  have zero : x.s.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8) := by
    rw [(get_put x.s.regs .menvcfg .pmpcfg_n 0#64 (by decide)).symm.trans r.1.cfg]
    congr 1
    apply Vector.ext
    intro i hi
    have := cfg i hi
    rw [getElem!_pos a.cfg i hi] at this
    simp [this]
  obtain ⟨s6, st6, a6⟩ := step_reg a5.own
    (atk a5.own l5 5 h5 0x3a0022f3#32 (by decide +kernel) _ dec_3a0022f3 rfl (by decide))
    5 0#64 (fun u m h e => by
      have z : u.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8) := by
        rw [e]; unfold next
        simp only [Std.ExtDHashMap.get?_insert]
        simpa using (keep5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero
      exact exec_csrr_pmpcfg h 5#5 0x3A0#12 (by decide) z)
    (fun _ _ E t1 => ⟨E, .csrr_pmpcfg 5#5 0x3A0#12 (by decide) (by
    rw [next_reg _ _ _ (by decide) (by decide)]
    exact (keep5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero), t1⟩)
  refine adv hG a5.own h5 st6 (by decide +kernel) (fun _ _ => rfl) ?_
  have h6 : s6.regs.get? .PC = some (ip 6) := a6.pc.trans (by rw [pc_plus 5 (by decide)])
  have l6 : Loaded s6 := fun c hc => by rw [a6.mem]; exact l5 c hc
  have z6 : xval s6.regs 5 = 0#64 := (a6.x 5).trans (set_same _ _ _ (by decide))
  obtain ⟨s7, st7, a7⟩ := step_untaken a6.own
    (atk a6.own l6 6 h6 0x1c029663#32 (by decide +kernel) _ dec_1c029663 rfl (by decide))
    h6 (by decide +kernel)
    (by rw [show xval s6.regs (5#5 : BitVec 5).toFin = 0#64 from z6]; rfl)
  refine adv hG a6.own h6 st7 (by decide +kernel) (fun _ _ => rfl) ?_
  have h7 : s7.regs.get? .PC = some (ip 7) := a7.pc.trans (by rw [pc_plus 6 (by decide)])
  have l7 : Loaded s7 := fun c hc => by rw [a7.mem]; exact l6 c hc
  have keep7 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s7.regs.get? q = x.s.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a7.frame q c1 c2 c3 c4 c5 c2).trans
      ((a6.frame q c1 c2 c3 c4 c5 c2).trans (keep5 q c1 c2 c3 c4 c5 c6))
  obtain ⟨s8, st8, a8⟩ := step_reg a7.own
    (atk a7.own l7 7 h7 0x3a2022f3#32 (by decide +kernel) _ dec_3a2022f3 rfl (by decide))
    5 0#64 (fun u m h e => by
      have z : u.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8) := by
        rw [e]; unfold next
        simp only [Std.ExtDHashMap.get?_insert]
        simpa using (keep7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero
      exact exec_csrr_pmpcfg h 5#5 0x3A2#12 (by decide) z)
    (fun _ _ E t1 => ⟨E, .csrr_pmpcfg 5#5 0x3A2#12 (by decide) (by
    rw [next_reg _ _ _ (by decide) (by decide)]
    exact (keep7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero), t1⟩)
  refine adv hG a7.own h7 st8 (by decide +kernel) (fun _ _ => rfl) ?_
  have h8 : s8.regs.get? .PC = some (ip 8) := a8.pc.trans (by rw [pc_plus 7 (by decide)])
  have l8 : Loaded s8 := fun c hc => by rw [a8.mem]; exact l7 c hc
  have z8 : xval s8.regs 5 = 0#64 := (a8.x 5).trans (set_same _ _ _ (by decide))
  obtain ⟨s9, st9, a9⟩ := step_untaken a8.own
    (atk a8.own l8 8 h8 0x1c029263#32 (by decide +kernel) _ dec_1c029263 rfl (by decide))
    h8 (by decide +kernel)
    (by rw [show xval s8.regs (5#5 : BitVec 5).toFin = 0#64 from z8]; rfl)
  refine adv hG a8.own h8 st9 (by decide +kernel) (fun _ _ => rfl) ?_
  have h9 : s9.regs.get? .PC = some (ip 9) := a9.pc.trans (by rw [pc_plus 8 (by decide)])
  have l9 : Loaded s9 := fun c hc => by rw [a9.mem]; exact l8 c hc
  have keep9 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s9.regs.get? q = x.s.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a9.frame q c1 c2 c3 c4 c5 c2).trans
      ((a8.frame q c1 c2 c3 c4 c5 c2).trans (keep7 q c1 c2 c3 c4 c5 c6))
  -- 9: csrw menvcfg, zero
  obtain ⟨s10, st10, a10, menv10⟩ := step_menvcfg a9.own
    (atk a9.own l9 9 h9 0x30a01073#32 (by decide +kernel) _ dec_30a01073 rfl (by decide))
    (by
      obtain ⟨o, ho, z⟩ := b.menv
      exact ⟨o, (keep9 .menvcfg (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ho, z⟩)
  refine adv hG a9.own h9 st10 (by decide +kernel) (fun _ _ => rfl) ?_
  have h10 : s10.regs.get? .PC = some (ip 10) := a10.pc.trans (by rw [pc_plus 9 (by decide)])
  have l10 : Loaded s10 := fun c hc => by rw [a10.mem]; exact l9 c hc
  -- 10: jal blk_init
  obtain ⟨s11, st11, a11⟩ := step_jump a10.own
    (atk a10.own l10 10 h10 0x7a4010ef#32 (by decide +kernel) _ dec_7a4010ef rfl (by decide))
    at_blkInit 1 (ip 11) (fun u m h e => by
      have v : ip 10 + sign_extend (m := 64) (6052#21) = at_blkInit := by decide +kernel
      have hpc : u.regs.get? .PC = some (ip 10) := by rw [e, next_pc]; exact h10
      have np : u.regs.get? .nextPC = some (ip 11) := by
        rw [e, next_npc, pc_plus 10 (by decide)]
      have := exec_jal h 6052#21 1#5 (ip 10) (ip 11) hpc np (by rw [v]; decide +kernel)
      rw [v] at this; exact this)
    (rdy_jal 6052#21 1#5 h10 (by decide +kernel))
  refine adv hG a10.own h10 st11 (by decide +kernel) (fun _ _ => rfl) ?_
  have keep11 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s11.regs.get? q = (noMenv x.s).regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => by
      by_cases e : q = .menvcfg
      · subst e
        refine (a11.frame _ c1 c2 c3 c4 c5 c2).trans (menv10.trans ?_)
        show _ = (x.s.regs.insert .menvcfg 0#64).get? .menvcfg
        simp [Std.ExtDHashMap.get?_insert]
      refine (a11.frame q c1 c2 c3 c4 c5 c2).trans ((a10.frame q c1 c2 c3 c4 c5 e).trans
        ((keep9 q c1 c2 c3 c4 c5 c6).trans (get_put _ _ _ _ (Ne.symm e)).symm))
  have priv : s11.regs.get? .cur_privilege = some .Machine := by
    obtain ⟨m, h⟩ := a11.own.mach; exact h.priv
  have tvec : s11.regs.get? .mtvec = some at_panic := by
    have k : ∀ {s t : St} {p x' m'}, After s t p x' m' → t.regs.get? .mtvec = s.regs.get? .mtvec :=
      fun a => a.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [k a11, a10.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k a9, k a8, k a7, k a6, k a5, k a4]; exact tv
  refine done_ _ ⟨⟨a11.own, ⟨a11.pc, priv⟩, ?_, ?_, tvec, keep11⟩, rfl, rfl,
    rfl⟩
  · rw [a11.mem, a10.mem, a9.mem, a8.mem, a7.mem, a6.mem, a5.mem, a4.mem, a3.mem, a2.mem, a1.mem]
    rfl
  · exact (a11.x 1).trans (set_same _ _ _ (by decide))

theorem start_init {v blocks u program} {x : Mc} (b : BootFor MisaOk image u program x) :
    Until image v blocks (Good image v blocks u x.disk)
      (fun c => AtInit (noMenv x.s) c.s ∧ c.disk = x.disk ∧ c.out = x.out ∧ c.round = x.round) x :=
  start_init_gen b closed_until (fun c h => .here c h)

theorem free_next {s : St} (own : Own s) (pc a : BitVec 64) (w : Nat)
    (acc : MemoryAccessType mem_payload) (hw : w < 2 ^ 64) : PmpFree (next s pc) a w acc := by
  have keeps : ∀ q : Register, q ≠ .minstret_increment → q ≠ .nextPC →
      (next s pc).regs.get? q = s.regs.get? q := fun q h1 h2 => by
    unfold next
    rw [show ∀ (r : Proven.Regs), (r.insert .nextPC (BitVec.addInt pc 4)).get? q = r.get? q from
      fun r => get_put r _ _ _ (fun e => h2 e.symm)]
    exact get_put _ _ _ _ (fun e => h1 e.symm)
  intro t hc ha
  exact own.free a w acc hw t (hc.trans (keeps _ (by decide) (by decide)))
    (ha.trans (keeps _ (by decide) (by decide)))

/-- after a driver's call the kernel's state is in order again -/
theorem own_after {s t : St} (own : Own s) (csr : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC →
      r ≠ .minstret → r ≠ .minstret_increment → t.regs.get? r = s.regs.get? r)
    (there : ∀ r, s.regs.contains r = true → t.regs.contains r = true) : Own t := by
  obtain ⟨m, h⟩ := own.mach
  have f := fun q (a : q ∉ Proven.xregs ∧ q ≠ .PC ∧ q ≠ .nextPC ∧ q ≠ .minstret ∧
      q ≠ .minstret_increment) => csr q a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  have has : ∀ q : Register, (∃ v, s.regs.get? q = some v) → ∃ v, t.regs.get? q = some v := by
    intro q ⟨v, e⟩
    have c : s.regs.contains q = true := by
      rw [Std.ExtDHashMap.contains_eq_isSome_get?, e]; rfl
    have := there q c
    rw [Std.ExtDHashMap.contains_eq_isSome_get?] at this
    exact Option.isSome_iff_exists.1 this
  refine ⟨⟨m, ?_⟩, ?_, has _ own.pa, has _ own.npc⟩
  · exact
      { priv := (f .cur_privilege (by decide)).trans h.priv
        hart := (f .hart_state (by decide)).trans h.hart
        misa := h.misa.of (f .misa (by decide))
        mstatus := (f .mstatus (by decide)).trans h.mstatus
        mie0 := h.mie0, mprv := h.mprv, sxl := h.sxl
        mcountinhibit := (f .mcountinhibit (by decide)).trans h.mcountinhibit
        minstretcfg := (f .minstretcfg (by decide)).trans h.minstretcfg
        minstret := has _ h.minstret
        mideleg := has _ h.mideleg
        mip := has _ h.mip
        mie := has _ h.mie
        sig_meip := has _ h.sig_meip
        sig_seip := has _ h.sig_seip
        elp := (f .elp (by decide)).trans h.elp
        mseccfg := (f .mseccfg (by decide)).trans h.mseccfg
        htif := (f .htif_tohost_base (by decide)).trans h.htif
        pma := (f .pma_regions (by decide)).trans h.pma
        xs := fun r hr => there r (h.xs r hr) }
  · obtain ⟨c, hc, z⟩ := own.off
    exact ⟨c, (f .pmpcfg_n (by decide)).trans hc, z⟩

/-- the start-up call can be made -/
def withRegs (t : St) (r : Proven.Regs) : St := { t with regs := r }
def initNext (blocks : UInt64) (x : Mc) : Mc :=
  let r := (x.s.regs.insert .PC (xval x.s.regs 1)).insert .x27 (BitVec.ofNat 64 blocks.toNat)
  ⟨withRegs x.s r, x.disk, x.out, x.round⟩

theorem init_can (blocks : UInt64) (x : Mc) (own : Own x.s) :
    InitDoes image blocks x (initNext blocks x) := by
  unfold initNext withRegs
  have keep : ∀ q : Register, Register.PC ≠ q → Register.x27 ≠ q →
      ((x.s.regs.insert .PC (xval x.s.regs 1)).insert .x27 (BitVec.ofNat 64 blocks.toNat)).get? q =
        x.s.regs.get? q := fun q h1 h2 => by
    rw [get_put _ _ _ _ h2, get_put _ _ _ _ h1]
  have val : ∀ j : Fin 32, j ≠ 27 →
      xval ((x.s.regs.insert .PC (xval x.s.regs 1)).insert .x27 (BitVec.ofNat 64 blocks.toNat)) j =
        xval x.s.regs j := fun j hj => by
    have e : (x.s.regs.insert .PC (xval x.s.regs 1)).insert .x27 (BitVec.ofNat 64 blocks.toNat) =
        xset (x.s.regs.insert .PC (xval x.s.regs 1)) 27 (BitVec.ofNat 64 blocks.toNat) := rfl
    rw [e, Proven.xval_xset, if_neg (fun h => hj h.1), Proven.xval_insert_other (by decide)]
  refine
    { ret := fun j hj => val j (fun e => by subst e; simp at hj)
      back := ?_
      csr := fun r h1 h2 _ _ _ => keep r (fun e => h2 e.symm)
        (fun e => h1 (e ▸ by decide))
      there := fun r h => by
        show ((x.s.regs.insert .PC _).insert .x27 _).contains r = true
        simp [Std.ExtDHashMap.contains_insert, h]
      bytes := fun _ h => h
      blocks := ?_
      mem := fun _ _ => rfl
      rest := ⟨rfl, rfl, rfl⟩ }
  · show ((x.s.regs.insert .PC (xval x.s.regs 1)).insert .x27 _).get? .PC = _
    rw [get_put _ _ _ _ (by decide)]
    simp [Std.ExtDHashMap.get?_insert, reg]
  · show (xval ((x.s.regs.insert .PC (xval x.s.regs 1)).insert .x27
        (BitVec.ofNat 64 blocks.toNat)) 27).toNat = _
    have e : ∀ m : Proven.Regs, m.insert .x27 (BitVec.ofNat 64 blocks.toNat) =
        xset m 27 (BitVec.ofNat 64 blocks.toNat) := fun _ => rfl
    rw [e, Proven.xval_xset, if_pos ⟨rfl, by decide⟩, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt blocks.toNat_lt

/-- the state at the top of the loop, as the start code leaves it -/
structure AtRun (s0 s : St) : Prop where
  own : Own s
  here : atM s image.run
  p : xval s.regs 8 = at_P
  mtvec : s.regs.get? .mtvec = some at_panic
  mem : ∀ a, ¬ (at_queue.toNat ≤ a ∧ a < at_queueEnd.toNat) → ¬ (0x80100010 ≤ a ∧ a < 0x80100018) →
    s.mem[a]? = s0.mem[a]?
  frame : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret → r ≠ .minstret_increment →
    r ≠ .mtvec → s.regs.get? r = s0.regs.get? r
  ram : Present s 0x80000000 0x82000000

/-- the number of blocks is where `decide` reads it -/
def Blocks (blocks : UInt64) (s : St) : Prop := Word s.mem 0x80100010 (BitVec.ofNat 64 blocks.toNat)

theorem start_run_gen {v : Driver} {blocks : UInt64} {u program} {x : Mc} (b : BootFor MisaOk image u program x)
    {G : Mc → Prop} (hG : Closed v blocks u x.disk G)
    (done_ : ∀ c, (fun c => (AtRun (noMenv x.s) c.s ∧ Blocks blocks c.s) ∧ c.disk = x.disk ∧ c.out = x.out ∧
         c.round = x.round) c → G c) :
    G x := by
  refine start_init_gen b hG fun c hc => ?_
  obtain ⟨at_, dk, ou, rn⟩ := hc
  have nat_ : ∀ d, d ≠ image.blkInit → ¬ atM c.s d := fun d ne h =>
    ne (Option.some.inj (h.1.symm.trans at_.here.1))
  have s0 : Good image v blocks u x.disk c := by
    refine ⟨fun n _ => by rw [dk], nat_ _ (by decide +kernel), fun _ => ?_,
      not_back at_.here.1 (by decide +kernel)⟩
    exact ⟨_, Step.init c _ at_.here (init_can blocks c at_.own)⟩
  have more : ∃ y, Step image v blocks c y :=
    ⟨_, Step.init c _ at_.here (init_can blocks c at_.own)⟩
  refine hG c s0 (here_own at_.own at_.here.1 (by decide +kernel)) (quiet_at at_.here.1 (by decide +kernel)) more
    (fun y h => ?_)
  cases h with
  | cpu s' _ nd => exact absurd at_.here (nd _ (by simp))
  | io _ h' _ => exact absurd h' (nat_ _ (by decide +kernel))
  | put _ h' _ => exact absurd h' (nat_ _ (by decide +kernel))
  | time user =>
    obtain ⟨m, mh⟩ := at_.own.mach
    exact absurd (user.symm.trans mh.priv) (by simp)
  | init _ _ d =>
    obtain ⟨dk', ou', rn'⟩ := d.rest
    have own := own_after at_.own d.csr d.there
    have h11 : y.s.regs.get? .PC = some (ip 11) := d.back.trans (by
      show some (xval c.s.regs 1) = _
      rw [at_.ra])
    have above : ∀ a, a < 0x80100000 → y.s.mem[a]? = c.s.mem[a]? := fun a ha =>
      d.mem a (fun r hr => by
        simp only [List.mem_singleton] at hr
        subst hr
        exact .inl (Nat.lt_of_lt_of_le ha (by decide +kernel)))
    have low : ∀ p ∈ image.code, p.1 < 0x80100000 := fun p hp => by
      obtain ⟨k, hk, e⟩ := List.mem_mapIdx.1 hp
      have := text_small
      subst e; show 0x80000000 + k < _; omega
    have l11 : Loaded y.s := fun p hp => by
      rw [above _ (low p hp), at_.mem]; exact b.code p hp
    have dkx : ∀ n, ¬ may u.write n → y.disk n = x.disk n := fun n _ => by rw [dk', dk]
    have count : (xval y.s.regs 27).toNat = blocks.toNat := d.blocks
    -- 11, 12: la t0, blocks
    obtain ⟨s12, st12, a12⟩ := step_reg own
      (atk own l11 11 h11 0x00100297#32 (by decide +kernel) _ dec_00100297 rfl (by decide))
      5 0x8010002c#64 (fun u m h e => by
        have hpc : u.regs.get? .PC = some (ip 11) := by rw [e, next_pc]; exact h11
        have := exec_auipc h 256#20 5#5 (ip 11) hpc
        have v : ip 11 + sign_extend (m := 64) ((256#20 : BitVec 20) ++ (0#12 : BitVec 12)) =
            0x8010002c#64 := by decide +kernel
        rw [v] at this; exact this)
    refine adv hG own h11 st12 (by decide +kernel) dkx ?_
    have h12 : s12.regs.get? .PC = some (ip 12) := a12.pc.trans (by rw [pc_plus 11 (by decide)])
    have l12 : Loaded s12 := fun p hp => by rw [a12.mem]; exact l11 p hp
    have r12 : xval s12.regs 5 = 0x8010002c#64 := (a12.x 5).trans (set_same _ _ _ (by decide))
    obtain ⟨s13, st13, a13⟩ := step_reg a12.own
      (atk a12.own l12 12 h12 0xfe428293#32 (by decide +kernel) _ dec_fe428293 rfl (by decide))
      5 0x80100010#64 (fun u m h e => by
        have w : xval u.regs (5#5 : BitVec 5).toFin + sign_extend (m := 64) (4068#12) =
            0x80100010#64 := by
          show xval u.regs 5 + _ = _
          rw [e, next_x, r12]; decide +kernel
        have := exec_addi h 4068#12 5#5 5#5
        rw [w] at this; exact this)
    refine adv hG a12.own h12 st13 (by decide +kernel) dkx ?_
    have h13 : s13.regs.get? .PC = some (ip 13) := a13.pc.trans (by rw [pc_plus 12 (by decide)])
    have l13 : Loaded s13 := fun p hp => by rw [a13.mem]; exact l12 p hp
    have r13 : xval s13.regs 5 = 0x80100010#64 := (a13.x 5).trans (set_same _ _ _ (by decide))
    have n13 : xval s13.regs 27 = xval y.s.regs 27 :=
      (a13.x 27).trans ((set_other _ _ _ _ (by decide)).trans
        ((a12.x 27).trans (set_other _ _ _ _ (by decide))))
    -- 13: sd s11, 0(t0)
    obtain ⟨s14, st14, a14⟩ := step_mem a13.own
      (atk a13.own l13 13 h13 0x01b2b023#32 (by decide +kernel) _ dec_01b2b023 rfl (by decide))
      (put8 s13.mem 0x80100010 (xval y.s.regs 27)) (fun u m h e => by
        have pmp : PmpFree u 0x80100010#64 8 (.Store .Data) := by
          rw [e]; exact free_next a13.own _ _ _ _ (by decide)
        have adr : xval u.regs (5#5 : BitVec 5).toFin + (0#12 : BitVec 12).signExtend 64 =
            0x80100010#64 := by
          show xval u.regs 5 + _ = _
          rw [e, next_x, r13]; decide +kernel
        have := exec_sd h 0#12 27#5 5#5 0x80100010#64 adr
          ⟨by decide, by decide, by decide, pmp⟩
        have v : xval u.regs (27#5 : BitVec 5).toFin = xval y.s.regs 27 := by
          show xval u.regs 27 = _
          rw [e, next_x, n13]
        have um : u.mem = s13.mem := by rw [e]; rfl
        rw [v, um] at this
        unfold put8
        simpa using this)
      (fun _ _ E t1 => ⟨E, .sd 0#12 27#5 5#5 0x80100010#64
        (by rw [next_x, show xval s13.regs (5#5 : BitVec 5).toFin = _ from r13]; decide +kernel)
        ⟨by decide, by decide, by decide, free_next a13.own _ _ _ _ (by decide)⟩ (.inr t1) (.inr t1), t1⟩)
    refine adv hG a13.own h13 st14 (by decide +kernel) dkx ?_
    have h14 : s14.regs.get? .PC = some (ip 14) := a14.pc.trans (by rw [pc_plus 13 (by decide)])
    have far : ∀ a, ¬ (0x80100010 ≤ a ∧ a < 0x80100018) → s14.mem[a]? = s13.mem[a]? := fun a ha => by
      rw [a14.mem, get_put8, if_neg ha]
    have l14 : Loaded s14 := fun p hp => by
      have := low p hp
      rw [far _ (by omega)]; exact l13 p hp
    -- 14, 15: la s0, P
    obtain ⟨s15, st15, a15⟩ := step_reg a14.own
      (atk a14.own l14 14 h14 0x00100417#32 (by decide +kernel) _ dec_00100417 rfl (by decide))
      8 0x80100038#64 (fun u m h e => by
        have hpc : u.regs.get? .PC = some (ip 14) := by rw [e, next_pc]; exact h14
        have := exec_auipc h 256#20 8#5 (ip 14) hpc
        have v : ip 14 + sign_extend (m := 64) ((256#20 : BitVec 20) ++ (0#12 : BitVec 12)) =
            0x80100038#64 := by decide +kernel
        rw [v] at this; exact this)
    refine adv hG a14.own h14 st15 (by decide +kernel) dkx ?_
    have h15 : s15.regs.get? .PC = some (ip 15) := a15.pc.trans (by rw [pc_plus 14 (by decide)])
    have l15 : Loaded s15 := fun p hp => by rw [a15.mem]; exact l14 p hp
    have r15 : xval s15.regs 8 = 0x80100038#64 := (a15.x 8).trans (set_same _ _ _ (by decide))
    obtain ⟨s16, st16, a16⟩ := step_reg a15.own
      (atk a15.own l15 15 h15 0xff040413#32 (by decide +kernel) _ dec_ff040413 rfl (by decide))
      8 at_P (fun u m h e => by
        have w : xval u.regs (8#5 : BitVec 5).toFin + sign_extend (m := 64) (4080#12) = at_P := by
          show xval u.regs 8 + _ = _
          rw [e, next_x, r15]; decide +kernel
        have := exec_addi h 4080#12 8#5 8#5
        rw [w] at this; exact this)
    refine adv hG a15.own h15 st16 (by decide +kernel) dkx ?_
    have h16 : s16.regs.get? .PC = some (ip 16) := a16.pc.trans (by rw [pc_plus 15 (by decide)])
    have priv : s16.regs.get? .cur_privilege = some .Machine := by
      obtain ⟨m, h⟩ := a16.own.mach; exact h.priv
    have frame : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
        r ≠ .minstret_increment → s16.regs.get? r = y.s.regs.get? r := fun q c1 c2 c3 c4 c5 =>
      (a16.frame q c1 c2 c3 c4 c5 c2).trans ((a15.frame q c1 c2 c3 c4 c5 c2).trans
        ((a14.frame q c1 c2 c3 c4 c5 c2).trans ((a13.frame q c1 c2 c3 c4 c5 c2).trans
          (a12.frame q c1 c2 c3 c4 c5 c2))))
    have mem16 : s16.mem = s14.mem := a16.mem.trans a15.mem
    refine done_ _ ⟨⟨⟨a16.own, ⟨h16, priv⟩, ?_, ?_, ?_, ?_, ?_⟩,
      ?_⟩, dk'.trans dk, ou'.trans ou, rn'.trans rn⟩
    · exact (a16.x 8).trans (set_same _ _ _ (by decide))
    · exact (frame _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((d.csr _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans at_.mtvec)
    · intro a q w
      show s16.mem[a]? = _
      rw [mem16, far a w, a13.mem, a12.mem, d.mem a (fun r hr => by
        simp only [List.mem_singleton] at hr
        subst hr
        show a < at_queue.toNat ∨ at_queueEnd.toNat ≤ a
        omega), at_.mem]
    · intro r c1 c2 c3 c4 c5 c6
      exact (frame r c1 c2 c3 c4 c5).trans ((d.csr r c1 c2 c3 c4 c5).trans
        (at_.frame r c1 c2 c3 c4 c5 c6))
    · intro a lo hi
      show (s16.mem[a]?).isSome = true
      have here : (y.s.mem[a]?).isSome = true := d.bytes a (by rw [at_.mem]; exact b.ram a lo hi)
      rw [mem16, a14.mem, get_put8]
      split
      · rfl
      · rw [a13.mem, a12.mem]; exact here
    · intro i hi
      show s16.mem[0x80100010 + i]? = _
      rw [mem16, a14.mem, get_put8, if_pos (by omega)]
      have e : xval y.s.regs 27 = BitVec.ofNat 64 blocks.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, count]
        exact (Nat.mod_eq_of_lt blocks.toNat_lt).symm
      rw [e, Nat.add_sub_cancel_left]

theorem start_run {v : Driver} {blocks : UInt64} {u program} {x : Mc} (b : BootFor MisaOk image u program x) :
    Until image v blocks (Good image v blocks u x.disk)
      (fun c => (AtRun (noMenv x.s) c.s ∧ Blocks blocks c.s) ∧ c.disk = x.disk ∧ c.out = x.out ∧
        c.round = x.round) x :=
  start_run_gen b closed_until (fun c h => .here c h)

end Restricted.Kernel
