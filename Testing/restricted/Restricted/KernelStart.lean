/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- From the reset to the top of the loop. -/
import Restricted.KernelPath
import Restricted.KernelDec
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

def Loaded (s : St) : Prop := ∀ c ∈ image.code, s.mem[c.1]? = some c.2

/-- the address of the `k`-th instruction word -/
def ip (k : Nat) : BitVec 64 := BitVec.ofNat 64 (0x80000000 + 4 * k)

theorem atk {s : St} (own : Own s) (loaded : Loaded s) (k : Nat) (here : s.regs.get? .PC = some (ip k))
    (w : BitVec 32) (hw : kernelText[k]? = some w) (i : instruction)
    (decode : ∀ u m, Mach u m → ext_decode w u = .ok i u) (plain : is_lpad_instruction i = false)
    (long : isRVC (w.setWidth 16) = false) : At s (ip k) w i := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 hw
  have c := code_at own loaded k hk (by rw [e]; exact long)
  rw [e] at c
  exact ⟨here, c, fun m u h => decode u m h, plain⟩

/-- one instruction of ours, then the rest -/
theorem adv {v blocks} {Safe P : Mc → Prop} {x : Mc} {t : St} {p : BitVec 64} {b : Bool}
    (own : Own x.s) (here : x.s.regs.get? .PC = some p)
    (st : try_step 0 false x.s = .ok b t)
    (ne : p ≠ image.blkInit ∧ p ≠ image.blkIo ∧ p ≠ image.putn ∧ p ≠ image.run)
    (safe : Safe x) (k : Until image v blocks Safe P { x with s := t }) :
    Until image v blocks Safe P x := by
  have no : ∀ d, p ≠ d → ¬ atM x.s d := fun d n h => by
    have e : x.s.regs.get? .PC = some d := h.1
    rw [here] at e; exact n (Option.some.inj e)
  refine .step x safe fun y h => ?_
  obtain ⟨round, e, _, keeps⟩ := only_next own st (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact no _ ne.1
    · exact no _ ne.2.1
    · exact no _ ne.2.2.1) h
  rw [keeps (no _ ne.2.2.2)] at e
  subst e
  exact k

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
    (no : taken op (xval s.regs r1.toFin) (xval s.regs r2.toFin) = false) :
    ∃ t, try_step 0 false s = .ok false t ∧ After s t (BitVec.addInt pc 4) (xval s.regs) s.mem :=
  step_mem own a s.mem (fun u m h e => by
    have hpc : u.regs.get? .PC = some pc := by rw [e, next_pc]; exact here
    have := exec_branch h i r2 r1 op pc hpc al
    have n : taken op (xval u.regs r1.toFin) (xval u.regs r2.toFin) = false := by
      rw [e, next_x, next_x]; exact no
    rw [n] at this
    have m : { u with mem := s.mem } = u := by rw [e]; rfl
    rw [m]; simpa using this)

/-- of a reset state, up to the call of the disk driver: ten instructions -/
theorem start_init {v blocks u program} {x : Mc} (b : Boot image u program x) :
    Until image v blocks (fun c => c.disk = x.disk ∧ ¬ atM c.s image.panic)
      (fun c => AtInit x.s c.s ∧ c.disk = x.disk ∧ c.out = x.out ∧ c.round = x.round) x := by
  obtain ⟨a, r, cfg, _⟩ := b.machine
  have own0 : Own x.s := ⟨⟨a.m, r.1.mach⟩, ⟨a.cfg, r.1.cfg, cfg⟩, ⟨a.pa, r.1.pa⟩, r.1.nextPC⟩
  have load0 : Loaded x.s := b.code
  have pc0 : x.s.regs.get? .PC = some (ip 0) := b.at_start
  have safe : ∀ (s : St) (k : Nat), s.regs.get? .PC = some (ip k) → ip k ≠ image.panic →
      (fun c : Mc => c.disk = x.disk ∧ ¬ atM c.s image.panic) { x with s := s } :=
    fun s k h ne => ⟨rfl, fun q => ne (Option.some.inj (h.symm.trans q.1))⟩
  -- 0: auipc t0, 0
  obtain ⟨s1, st1, a1⟩ := step_reg own0
    (atk own0 load0 0 pc0 0x00000297#32 (by decide +kernel) _ dec_00000297 rfl (by decide))
    5 (ip 0) (fun u m h e => by
      have hpc : u.regs.get? .PC = some (ip 0) := by rw [e, next_pc]; exact pc0
      have := exec_auipc h 0#20 5#5 (ip 0) hpc
      have v : ip 0 + sign_extend (m := 64) ((0#20 : BitVec 20) ++ (0#12 : BitVec 12)) = ip 0 := by
        decide +kernel
      rw [v] at this; exact this)
  refine adv own0 pc0 st1 (by decide +kernel) (safe _ 0 pc0 (by decide +kernel)) ?_
  have h1 : s1.regs.get? .PC = some (ip 1) := a1.pc.trans (by rw [pc_plus 0 (by decide)])
  have l1 : Loaded s1 := fun c hc => by rw [a1.mem]; exact load0 c hc
  -- 1: addi t0, t0, panic
  obtain ⟨s2, st2, a2⟩ := step_reg a1.own
    (atk a1.own l1 1 h1 0x21c28293#32 (by decide +kernel) _ dec_21c28293 rfl (by decide))
    5 at_panic (fun u m h e => by
      have v5 : xval u.regs 5 = ip 0 := by
        rw [e, next_x, a1.x 5, set_same _ _ _ (by decide)]
      have := exec_addi h 540#12 5#5 5#5
      have w : xval u.regs (5#5 : BitVec 5).toFin + sign_extend (m := 64) (540#12) = at_panic := by
        show xval u.regs 5 + _ = _
        rw [v5]; decide +kernel
      rw [w] at this; exact this)
  refine adv a1.own h1 st2 (by decide +kernel) (safe _ 1 h1 (by decide +kernel)) ?_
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
      (by decide)).trans r.1.mtvec)⟩
  refine adv a2.own h2 st3 (by decide +kernel) (safe _ 2 h2 (by decide +kernel)) ?_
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
  refine adv a3.own h3 st4 (by decide +kernel) (safe _ 3 h3 (by decide +kernel)) ?_
  have h4 : s4.regs.get? .PC = some (ip 4) := a4.pc.trans (by rw [pc_plus 3 (by decide)])
  have l4 : Loaded s4 := fun c hc => by rw [a4.mem]; exact l3 c hc
  have z4 : xval s4.regs 5 = 0#64 := (a4.x 5).trans (set_same _ _ _ (by decide))
  -- 4: bne t0, zero, panic
  obtain ⟨s5, st5, a5⟩ := step_untaken a4.own
    (atk a4.own l4 4 h4 0x20029663#32 (by decide +kernel) _ dec_20029663 rfl (by decide))
    h4 (by decide +kernel) (by rw [show xval s4.regs (5#5 : BitVec 5).toFin = 0#64 from z4]; rfl)
  refine adv a4.own h4 st5 (by decide +kernel) (safe _ 4 h4 (by decide +kernel)) ?_
  have h5 : s5.regs.get? .PC = some (ip 5) := a5.pc.trans (by rw [pc_plus 4 (by decide)])
  have l5 : Loaded s5 := fun c hc => by rw [a5.mem]; exact l4 c hc
  -- 5, 6: pmpcfg0
  have keep5 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s5.regs.get? q = x.s.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a5.frame q c1 c2 c3 c4 c5 c2).trans
      ((a4.frame q c1 c2 c3 c4 c5 c2).trans ((a3.frame q c1 c2 c3 c4 c5 c6).trans
        ((a2.frame q c1 c2 c3 c4 c5 c2).trans (a1.frame q c1 c2 c3 c4 c5 c2))))
  have zero : x.s.regs.get? .pmpcfg_n = some (Vector.replicate 64 0#8) := by
    rw [r.1.cfg]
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
  refine adv a5.own h5 st6 (by decide +kernel) (safe _ 5 h5 (by decide +kernel)) ?_
  have h6 : s6.regs.get? .PC = some (ip 6) := a6.pc.trans (by rw [pc_plus 5 (by decide)])
  have l6 : Loaded s6 := fun c hc => by rw [a6.mem]; exact l5 c hc
  have z6 : xval s6.regs 5 = 0#64 := (a6.x 5).trans (set_same _ _ _ (by decide))
  obtain ⟨s7, st7, a7⟩ := step_untaken a6.own
    (atk a6.own l6 6 h6 0x20029263#32 (by decide +kernel) _ dec_20029263 rfl (by decide))
    h6 (by decide +kernel)
    (by rw [show xval s6.regs (5#5 : BitVec 5).toFin = 0#64 from z6]; rfl)
  refine adv a6.own h6 st7 (by decide +kernel) (safe _ 6 h6 (by decide +kernel)) ?_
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
  refine adv a7.own h7 st8 (by decide +kernel) (safe _ 7 h7 (by decide +kernel)) ?_
  have h8 : s8.regs.get? .PC = some (ip 8) := a8.pc.trans (by rw [pc_plus 7 (by decide)])
  have l8 : Loaded s8 := fun c hc => by rw [a8.mem]; exact l7 c hc
  have z8 : xval s8.regs 5 = 0#64 := (a8.x 5).trans (set_same _ _ _ (by decide))
  obtain ⟨s9, st9, a9⟩ := step_untaken a8.own
    (atk a8.own l8 8 h8 0x1e029e63#32 (by decide +kernel) _ dec_1e029e63 rfl (by decide))
    h8 (by decide +kernel)
    (by rw [show xval s8.regs (5#5 : BitVec 5).toFin = 0#64 from z8]; rfl)
  refine adv a8.own h8 st9 (by decide +kernel) (safe _ 8 h8 (by decide +kernel)) ?_
  have h9 : s9.regs.get? .PC = some (ip 9) := a9.pc.trans (by rw [pc_plus 8 (by decide)])
  have l9 : Loaded s9 := fun c hc => by rw [a9.mem]; exact l8 c hc
  have keep9 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s9.regs.get? q = x.s.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a9.frame q c1 c2 c3 c4 c5 c2).trans
      ((a8.frame q c1 c2 c3 c4 c5 c2).trans (keep7 q c1 c2 c3 c4 c5 c6))
  -- 9, 10: call blk_init
  obtain ⟨s10, st10, a10⟩ := step_reg a9.own
    (atk a9.own l9 9 h9 0x00002097#32 (by decide +kernel) _ dec_00002097 rfl (by decide))
    1 0x80002024#64 (fun u m h e => by
      have hpc : u.regs.get? .PC = some (ip 9) := by rw [e, next_pc]; exact h9
      have := exec_auipc h 2#20 1#5 (ip 9) hpc
      have v : ip 9 + sign_extend (m := 64) ((2#20 : BitVec 20) ++ (0#12 : BitVec 12)) =
          0x80002024#64 := by decide +kernel
      rw [v] at this; exact this)
  refine adv a9.own h9 st10 (by decide +kernel) (safe _ 9 h9 (by decide +kernel)) ?_
  have h10 : s10.regs.get? .PC = some (ip 10) := a10.pc.trans (by rw [pc_plus 9 (by decide)])
  have l10 : Loaded s10 := fun c hc => by rw [a10.mem]; exact l9 c hc
  have r10 : xval s10.regs 1 = 0x80002024#64 := (a10.x 1).trans (set_same _ _ _ (by decide))
  obtain ⟨s11, st11, a11⟩ := step_jump a10.own
    (atk a10.own l10 10 h10 0x86c080e7#32 (by decide +kernel) _ dec_86c080e7 rfl (by decide))
    at_blkInit 1 (ip 11) (fun u m h e => by
      have v : xval u.regs (1#5 : BitVec 5).toFin + sign_extend (m := 64) (2156#12) =
          at_blkInit := by
        show xval u.regs 1 + _ = _
        rw [e, next_x, r10]; decide +kernel
      have np : u.regs.get? .nextPC = some (ip 11) := by
        rw [e, next_npc, pc_plus 10 (by decide)]
      exact exec_jalr_link h 2156#12 1#5 1#5 at_blkInit (ip 11) v (by decide +kernel) np)
  refine adv a10.own h10 st11 (by decide +kernel) (safe _ 10 h10 (by decide +kernel)) ?_
  have keep11 : ∀ q : Register, q ∉ Proven.xregs → q ≠ .PC → q ≠ .nextPC → q ≠ .minstret →
      q ≠ .minstret_increment → q ≠ .mtvec → s11.regs.get? q = x.s.regs.get? q :=
    fun q c1 c2 c3 c4 c5 c6 => (a11.frame q c1 c2 c3 c4 c5 c2).trans
      ((a10.frame q c1 c2 c3 c4 c5 c2).trans (keep9 q c1 c2 c3 c4 c5 c6))
  have priv : s11.regs.get? .cur_privilege = some .Machine := by
    obtain ⟨m, h⟩ := a11.own.mach; exact h.priv
  have tvec : s11.regs.get? .mtvec = some at_panic := by
    have k : ∀ {s t : St} {p x' m'}, After s t p x' m' → t.regs.get? .mtvec = s.regs.get? .mtvec :=
      fun a => a.frame _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [k a11, k a10, k a9, k a8, k a7, k a6, k a5, k a4]; exact tv
  refine .here _ ⟨rfl, fun q => ?_⟩ ⟨⟨a11.own, ⟨a11.pc, priv⟩, ?_, ?_, tvec, keep11⟩, rfl, rfl,
    rfl⟩
  · exact absurd (Option.some.inj (a11.pc.symm.trans q.1)) (by decide +kernel)
  · rw [a11.mem, a10.mem, a9.mem, a8.mem, a7.mem, a6.mem, a5.mem, a4.mem, a3.mem, a2.mem, a1.mem]
  · exact (a11.x 1).trans (set_same _ _ _ (by decide))

end Restricted.Kernel
