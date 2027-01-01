/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `LearnsNothing` is not about nothing past the first round: two starts whose disks differ in a
block the program may not read, and a program (`ecall`) that is served once and RUNS AGAIN in both,
with the same log. The program's second instruction is not followed. -/
import Link.NanoDoes
import Restricted.AlikeKernel
import Restricted.KernelBoot
import Restricted.WayEcall
import Restricted.KernelServes
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace Link
open Restricted Restricted.Kernel Box
open Proven (xval)

/-- one instruction, `ecall`; the rest of the window is zeros -/
def oneCall : List UInt8 := 0x73 :: List.replicate (winSize - 1) 0

theorem oneCall_length : oneCall.length = winSize := by
  rw [oneCall, List.length_cons, List.length_replicate]
  rfl

theorem oneCall_get (k : Nat) (h : k < 4) (l : k < oneCall.length) :
    oneCall[k].toBitVec = if k = 0 then 0x73#8 else 0#8 := by
  cases k with
  | zero => rfl
  | succ n =>
    have e : oneCall[n + 1] = 0 := by
      simp only [oneCall, List.getElem_cons_succ, List.getElem_replicate]
    rw [e, if_neg (Nat.succ_ne_zero n)]
    rfl

theorem second_round [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (v : Driver)
    (good : v.Good) (d : Disk) :
    ∃ z t, Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks)
        ⟨bootState oneCall, d, [], 0⟩ [none] z ∧
      atM z.s image.run ∧ z.round = 1 ∧ Sys image v kernelSetup.blocks z t ∧ User t.s ∧
      t.round = 2 := by
  have w0 := boot_witness oneCall oneCall_length
  let x : Mc := ⟨bootState oneCall, d, [], 0⟩
  have fit : Fits image kernelSetup := w0.1
  have b : Boot image kernelSetup oneCall x :=
    ⟨w0.2.misa, w0.2.menv, w0.2.machine, w0.2.hart0, w0.2.at_start, w0.2.code, w0.2.input, w0.2.window, w0.2.devices,
      ⟨rfl, rfl⟩, w0.2.ram⟩
  have nano : NanoDoes image := nanoDoes
  have rep := boot_rep oneCall
  show ∃ z t, Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks) x [none] z ∧ _
  /- to the first top of the loop -/
  have p0 : Restricted.Kernel.Path image (Restricted.Kernel.Step image v kernelSetup.blocks)
      (fun c => AtRun (noMenv x.s) c.s ∧ Top kernelSetup x.disk c ∧ c.round = 0 ∧
        Reach image v kernelSetup.blocks x c) x := by
    have p : Restricted.Kernel.Path image (Restricted.Kernel.Step image v kernelSetup.blocks) (fun c => (AtRun (noMenv x.s) c.s ∧
        Blocks kernelSetup.blocks c.s) ∧ c.disk = x.disk ∧ c.out = x.out ∧ c.round = x.round) x :=
      start_run_gen b.ok closed_path (fun c h => .here c h)
    exact (p.reach .here).bind (fun c ⟨⟨⟨at_, bl⟩, dk, _, rn⟩, r⟩ =>
      .here c ⟨at_, top_of_start b.ok fit at_ bl dk, rn, r⟩)
  obtain ⟨z0, ⟨run0, top0, round0, reach0⟩, ran0⟩ := p0.reached
  /- the words at `P` are still as loaded, and so is the window -/
  have keep : ∀ a, 0x80100028 ≤ a → (a < 0x80100200 ∨ 0x80400000 ≤ a) →
      z0.s.mem[a]? = x.s.mem[a]? := fun a lo hi => by
    have q : at_queue.toNat = 0x80101420 ∧ at_queueEnd.toNat = 0x801014a5 := by decide +kernel
    exact run0.mem a (by omega) (by omega)
  have len : regs0.length = 50 := by decide +kernel
  have inb : image.inbuf.toNat = 0x80100000 := by decide +kernel
  have loaded : Holds x.s 0x80100028 (Box.words regs0) :=
    holds_regs (u := { kernelSetup with blocks := 0 }) len (inb ▸ b.input)
  have held : ∀ j (h : j < 50), Word z0.s.mem (0x80100028 + 8 * j) (regs0[j]'(len ▸ h)).toBitVec := by
    intro j h i hi
    rw [keep _ (by omega) (by omega)]
    exact holds_word loaded j (len ▸ h) i hi
  /- from there into the box -/
  have down : ∀ s', AtDown z0.s s' → Restricted.Kernel.Path image (Restricted.Kernel.Step image v kernelSetup.blocks)
      (fun y => InUser kernelSetup x.disk y ∧ y.round = 1 ∧
        ∃ a w pc0 s', AtDown z0.s s' ∧
          MStart s' a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 pc0 w ∧
          Entered y.s a at_decideEnd.toNat at_P 0x80400000#64 0x80410000#64 pc0 ∧
          (∀ j, xval y.s.regs j = w j) ∧ a.mem = z0.s.mem)
      { z0 with s := s', round := z0.round + 1 } := fun s' ad =>
    into_box_gen (v := v) (blocks := kernelSetup.blocks) closed_path top0 fit ad
      { z0 with s := s', round := z0.round + 1 } top0.disk
      (fun y h _ _ _ rn ⟨a, w, pc0, start, ent, xs, am, _⟩ =>
        .here y ⟨h, by rw [rn]; show z0.round + 1 = 1; omega, a, w, pc0, s', ad, start, ent, xs, am⟩)
  have h := to_down_gen (v := v) (blocks := kernelSetup.blocks) closed_path top0 down
  have nu0 : ¬ User z0.s := not_user_of_priv run0.here.2
  obtain ⟨s1, st1⟩ := h.1
  obtain ⟨t, ⟨⟨iu, round1, a, w, pc0, s', ad, start, ent, xs, am⟩, rt⟩, ran1⟩ :=
    ((h.2 s1 st1).reach (.more _ _ reach0 st1)).reached
  have toT : Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks) x [] t := by
    have := ran0.append ((Restricted.Kernel.Ran.system (.here : Restricted.Kernel.Ran
      (Restricted.Kernel.Step image v kernelSetup.blocks) z0 [] z0) nu0 st1).append ran1)
    simpa using this
  /- what the program starts with -/
  have same : ∀ j (h : j < 50) (val : BitVec 64), Word a.mem (0x80100028 + 8 * j) val →
      val = (regs0[j]'(len ▸ h)).toBitVec := fun j h val wd => by
    rw [am] at wd
    exact (wordAt_word wd).symm.trans (wordAt_word (held j h))
  have P : at_P.toNat = 0x80100028 := by decide +kernel
  have pc : pc0 = 0x80400000#64 := by
    have := same 0 (by decide) pc0 (P ▸ start.word)
    rw [this]; rfl
  have x17 : w 17 = 0#64 := by
    have wd := start.words 17 (by decide) (by decide)
    have e : (at_P + BitVec.ofNat 64 (8 * (17 : Fin 32).val)).toNat = 0x80100028 + 8 * 17 := by
      decide +kernel
    rw [e] at wd
    have := same 17 (by decide) _ wd
    rw [this]; rfl
  have mtime : a.mtime = 0#64 ∧ a.mie = 0#64 ∧ a.x 13 = 10000000#64 := by
    have keepR : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
        r ≠ .minstret_increment → r ≠ .mcause → r ≠ .mtval → r ≠ .mtvec →
        s'.regs.get? r = (noMenv x.s).regs.get? r := fun r c1 c2 c3 c4 c5 c6 c7 c8 =>
      (ad.frame r c1 c2 c3 c4 c5 c6 c7).trans (run0.frame r c1 c2 c3 c4 c5 c8)
    refine ⟨?_, ?_, ?_⟩
    · have e := (keepR .mtime (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans ((noMenv_get _ _ (by decide)).trans rep.1.mtime)
      exact Option.some.inj (start.rep.1.mtime.symm.trans e)
    · have e := (keepR .mie (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans ((noMenv_get _ _ (by decide)).trans rep.1.mie)
      exact Option.some.inj (start.rep.1.mie.symm.trans e)
    · have e : a.x 13 = xval s'.regs 13 := (start.rep.1.x 13).symm ▸ rfl
      rw [e]; exact ad.a3
  /- the `ecall` -/
  obtain ⟨ip, hip, mtip⟩ := ent.mip
  obtain ⟨mi, hmi, _, m128⟩ := ent.mie
  obtain ⟨ms, mstat, mprv, sxl, _⟩ := ent.mstatus
  obtain ⟨sv, senv⟩ := ent.senvcfg
  cases m128 mtime.2.1
  have quiet : ip.getLsbD 7 = false := by
    have q : _get_Minterrupts_MTI ip = 0#1 := by
      rw [mtip, mtime.1, mtime.2.2]; rfl
    have := congrArg (fun z => z.getLsbD 0) q
    simpa [_get_Minterrupts_MTI, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb'] using this
  have opened := set8_on _ (set8_zero a.cfg)
  have bounds := pa_two a.pa (0x80400000#64 >>> 2) (0x80410000#64 >>> 2)
  have free : ∀ u : St, u.regs.get? .pmpcfg_n = t.s.regs.get? .pmpcfg_n →
      u.regs.get? .pmpaddr_n = t.s.regs.get? .pmpaddr_n →
      pmpCheck (.Physaddr 0x80400000#64) 4 (.InstructionFetch ()) .User u = .ok none u := by
    intro u c p
    refine user_fetch_free u _ _ (c.trans ent.cfg) (p.trans ent.pa) ?_ ?_ (0x80400000#64 >>> 2)
      (0x80410000#64 >>> 2) ?_ ?_ (by decide) 0x80400000#64 (by decide)
    · unfold openCfg8; exact opened.1
    · unfold openCfg8; exact opened.2
    · unfold openPa; exact bounds.1
    · unfold openPa; exact bounds.2
  have byte : ∀ k (h : k < 4), t.s.mem[0x80400000 + k]? =
      some (oneCall[k]'(Nat.lt_of_lt_of_le h (oneCall_length ▸ (show 4 ≤ winSize by decide)))).toBitVec := by
    intro k hk
    have far : ∀ (mm : Restricted.Bytes) (n : Nat) (v' : BitVec 64), n + 8 ≤ 400 →
        (put8 mm (at_P + BitVec.ofNat 64 n).toNat v')[0x80400000 + k]? =
          mm[0x80400000 + k]? := fun mm n v' hn => by
      have e : (at_P + BitVec.ofNat 64 n).toNat = 0x80100028 + n := by
        rw [BitVec.toNat_add, P, BitVec.toNat_ofNat]; omega
      rw [get_put8, if_neg (by omega)]
    have t1 : t.s.mem[0x80400000 + k]? = a.mem[0x80400000 + k]? := by
      rw [ent.mem]
      unfold saveOurs
      simp (discharger := decide) only [far]
    rw [t1, am, keep _ (by omega) (by omega)]
    exact b.window.2 k _
  have bytes : ∀ k < 4, t.s.mem[(0x80400000#64 : BitVec 64).toNat + k]? =
      some (if k = 0 then 0x73#8 else 0#8) := fun k hk => by
    have e : (0x80400000#64 : BitVec 64).toNat = 0x80400000 := by decide
    rw [e, byte k hk, oneCall_get k hk]
  obtain ⟨ws, step, mach, cause, epc, tval, kept⟩ := ecall_step t.s ip ms 0x80400000#64
    (BitVec.ofNat 64 (at_decideEnd.toNat + 4 * 78)) sv _ _ quiet ent.priv ent.hart ent.misa mstat
    mprv sxl ent.mideleg ent.medeleg hip hmi (ent.held _ (by simp)) (ent.held _ (by simp))
    ent.mcountinhibit ent.minstretcfg (ent.held _ (by simp)) ent.elp ent.mcause
    (ent.held _ (by simp)) (ent.held _ (by simp)) (ent.held _ (by simp)) (pc ▸ ent.pc) ent.mtvec
    (fun c => tvec_direct c (by decide +kernel) (by decide +kernel)) ent.satp senv ent.menvcfg
    ent.mseccfg ent.htif ent.pma ent.cfg ent.pa free (by decide) (by decide) (by decide)
    (bytes 0 (by decide)) (bytes 1 (by decide)) (bytes 2 (by decide)) (bytes 3 (by decide))
  have left : ¬ User ws := not_user_of_priv mach
  have userT : User t.s := ent.priv
  have logged : Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks) x [none]
      { t with s := ws } := by
    have e0 : try_step 0 true t.s = .ok false ws := by
      rcases step_cases step with c | ⟨i, e, _⟩
      · exact c
      · refine absurd ?_ left
        rw [e]
        exact (idle_get t.s i _ (by decide)).trans userT
    exact Restricted.Kernel.Ran.instr toT userT e0
  /- the way back and the kernel's answer -/
  obtain ⟨t0, lo, hi, ran, back⟩ := iu.way
  obtain ⟨z1, via, trapped, up, mem⟩ := back t.s ws ran ⟨0, false, false, step⟩ left
  obtain ⟨z1m, z1a⟩ := mem _ _ _ cause epc tval
  have rw1 : Reach image v kernelSetup.blocks x { t with s := ws } := reach_of_ran rt
    (Restricted.Kernel.Ran.instr (.here : Restricted.Kernel.Ran
      (Restricted.Kernel.Step image v kernelSetup.blocks) t [] t) userT (by
        rcases step_cases step with c | ⟨i, e, _⟩
        · exact c
        · refine absurd ?_ left
          rw [e]
          exact (idle_get t.s i _ (by decide)).trans userT))
  have graft : ∀ Q : Mc → Prop, Restricted.Kernel.Path image (Restricted.Kernel.Step image v kernelSetup.blocks) Q { t with s := z1 } →
      Restricted.Kernel.Path image (Restricted.Kernel.Step image v kernelSetup.blocks) Q { t with s := ws } := fun Q p =>
    via_gen (u := kernelSetup) (d0 := x.disk) closed_path via t iu.disk p
  obtain ⟨c1, e1, r1⟩ := (graft (· = { t with s := z1 }) (.here _ rfl)).reached
  subst e1
  have reach1 : Reach image v kernelSetup.blocks x { t with s := z1 } := reach_of_ran rw1 r1
  have at1 : atM z1 0x8000006c := by
    have e : (0x8000006c : BitVec 64) = Restricted.Kernel.ip 27 := by decide +kernel
    rw [e]; exact trapped.here
  obtain ⟨q, hq, input, _⟩ := trapped.input
  have holdq := holds_regs hq input
  have q17 : q.getD 17 0 = 0 := by
    have w17 : Word z1.mem (0x80100028 + 8 * 17) (xval ws.regs 17) := by
      rw [z1m]
      have item : ((8 * 17 : Nat), xval ws.regs 17) ∈ progWords (xval ws.regs) 0x80400000#64 8#64
          0#64 := by
        unfold progWords
        repeat' first
          | exact List.Mem.head _
          | apply List.Mem.tail
      have := prog_word ws.mem at_P (xval ws.regs) 0x80400000#64 8#64 0#64
        (by rw [P]; decide) _ _ item
      have e : (at_P + BitVec.ofNat 64 (8 * 17)).toNat = 0x80100028 + 8 * 17 := by decide +kernel
      rwa [e] at this
    have h17 := wordAt_word (holds_word holdq 17 (by omega))
    have v17 : xval ws.regs 17 = 0#64 := (kept 17).trans ((xs 17).trans x17)
    have : (q[17]'(by omega)).toBitVec = 0#64 :=
      h17.symm.trans ((wordAt_word w17).trans v17)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact UInt64.toBitVec_inj.1 this
  have a0 : Restricted.Kernel.reg z1 10 = 8 := z1a
  have served := Restricted.Kernel.serves.serves v good kernelSetup oneCall x { t with s := z1 }
    fit nano b reach1 at1 q hq holdq (windowOf z1.mem) (by simp [windowOf, winSize])
    (windowOf_holds trapped.ram)
  have e27 : atM z1 afterDown := at1
  have arrive := (arrive_path (v := v) (blocks := kernelSetup.blocks) (d0 := x.disk) good rfl fit
    nano { t with s := z1 } trapped iu.disk).reach reach1
  have both := path_first arrive (fun c h => h.1.arrived) served
  obtain ⟨z2, ⟨⟨arr, reach2⟩, ⟨bw, shows, right⟩⟩, r2⟩ := both.reached
  have goes : bw.stopped = false := by
    have call : decide (Restricted.Kernel.reg z1 10 = 8) = true := decide_eq_true a0
    have num : (callIn q).number = 0 := q17
    obtain ⟨⟨_, _, _, says, _⟩, _⟩ := right.other call (by rw [num]; decide)
      (by rw [num]; rintro ⟨h | h, _⟩ <;> exact absurd h (by decide))
      (by rw [num]; rintro ⟨h, _⟩; exact absurd h (by decide))
    exact says
  obtain ⟨_, _, _, _, _, _, phase, rn⟩ := shows
  have running : atM z2.s image.run := by
    rcases phase with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd (goes.symm.trans h) (by decide)
  have round2 : z2.round = 1 := rn.trans round1
  have toZ : Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks) x [none] z2 := by
    have := logged.append (r1.append r2)
    simpa using this
  /- and the program runs again -/
  have top2 := arr.top running
  have nu2 : ¬ User z2.s := not_user_of_priv running.2
  have down2 : ∀ s', AtDown z2.s s' → Restricted.Kernel.Path image (Restricted.Kernel.Step image v kernelSetup.blocks)
      (fun y => InUser kernelSetup x.disk y ∧ y.round = 2) { z2 with s := s', round := z2.round + 1 } :=
    fun s' ad => into_box_gen (v := v) (blocks := kernelSetup.blocks) closed_path top2 fit ad
      { z2 with s := s', round := z2.round + 1 } top2.disk
      (fun y h _ _ _ rn _ => .here y ⟨h, by rw [rn]; show z2.round + 1 = 2; omega⟩)
  have h2 := to_down_gen (v := v) (blocks := kernelSetup.blocks) closed_path top2 down2
  obtain ⟨s2, st2⟩ := h2.1
  obtain ⟨t2, ⟨⟨iu2, round3⟩, sys⟩, _⟩ := ((h2.2 s2 st2).keeping
    (J := Sys image v kernelSetup.blocks z2) (.step .here nu2 st2)
    (fun _ _ j ha st => .step j ha st)).reached (m := Restricted.Kernel.Step image v kernelSetup.blocks)
  obtain ⟨_, _, _, ran2, _⟩ := iu2.way
  exact ⟨z2, t2, toZ, running, round2, sys, ran2.user, round3⟩

/-- two starts with different secrets, the same log, both past a served call, the program running
again in both -/
theorem two_second_rounds [QuietHooks] [QuietMemory] [QuietDevices] [SilentCancel] (v : Driver)
    (good : v.Good) :
    ∃ x x' l z z' t t', TwoStarts image kernelSetup oneCall x x' ∧ x.disk 8 ≠ x'.disk 8 ∧
      ¬ may kernelSetup.read 8 ∧
      Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks) x l z ∧
      Restricted.Kernel.Ran (Restricted.Kernel.Step image v kernelSetup.blocks) x' l z' ∧
      Sys image v kernelSetup.blocks z t ∧ Sys image v kernelSetup.blocks z' t' ∧ User t.s ∧
      User t'.s ∧ t.round = 2 ∧ t'.round = 2 := by
  let blank : Disk := fun _ => Vector.replicate 512 0
  let other : Disk := fun n => if n = 8 then Vector.replicate 512 1 else Vector.replicate 512 0
  have w0 := boot_witness oneCall oneCall_length
  have boot : ∀ d : Disk, Boot image kernelSetup oneCall ⟨bootState oneCall, d, [], 0⟩ := fun d =>
    ⟨w0.2.misa, w0.2.menv, w0.2.machine, w0.2.hart0, w0.2.at_start, w0.2.code, w0.2.input, w0.2.window, w0.2.devices,
      ⟨rfl, rfl⟩, w0.2.ram⟩
  have hidden : ¬ may kernelSetup.read 8 := by
    rintro ⟨r, m, lo, hi⟩
    simp only [kernelSetup, List.mem_singleton] at m
    subst m
    exact absurd hi (by decide)
  obtain ⟨z, t, r, _, _, s, u, n⟩ := second_round v good blank
  obtain ⟨z', t', r', _, _, s', u', n'⟩ := second_round v good other
  refine ⟨_, _, _, z, z', t, t', ⟨boot blank, boot other, rfl, fun k m => ?_⟩, ?_, hidden, r, r',
    s, s', u, u', n, n'⟩
  · have : k ≠ 8 := fun e => hidden (e ▸ m)
    simp [blank, other, this]
  · intro e
    have := congrArg (fun b : Block => b[0]) e
    simp [blank, other] at this

end Link

#print axioms Link.two_second_rounds
