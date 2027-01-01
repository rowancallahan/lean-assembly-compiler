/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- AFTER THE END: from `stop` or `killed` the system goes one way, to an instruction that jumps to
itself. Nothing more is shown, no round ends, the program does not run (`Turns.halted`). The code
facts are those of `finish` (KernelCalls.lean) and `ending_safe` (KernelSafe.lean). -/
import Restricted.KernelSafe
import Restricted.AlikeRounds
open LeanRV64D LeanRV64D.Functions Sail

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Box
open Proven (xval)

local macro "W" k:num d:ident : term =>
  `((⟨by decide +kernel, $d, rfl, by decide⟩ : Word_ $k _ _))

/-- in Machine mode the program does not run -/
theorem not_user_of_priv {s : St} (h : s.regs.get? .cur_privilege = some .Machine) :
    ¬ User s := fun u => by
  have := h.symm.trans u
  cases this

/-- every step from `c` is the same instruction, until the one that jumps to itself -/
inductive Leads (u : Setup) (d0 : Disk) (v : Driver) (blocks : UInt64) : Mc → Prop where
  | done (c : Mc) : Spin u d0 c → Leads u d0 v blocks c
  | step (c : Mc) (t : St) : c.s.regs.get? .cur_privilege = some .Machine →
      (∀ y, Step image v blocks c y → y = { c with s := t }) →
      t.regs.get? .cur_privilege = some .Machine → ¬ Arrived image t →
      Leads u d0 v blocks { c with s := t } → Leads u d0 v blocks c

/-- one instruction of ours, then the rest -/
theorem lead {v blocks u d0} {c : Mc} {z : St} {k k' x m x' m'}
    (h : At_ z c.s k x m) (ours : Ours k) (_disk : ∀ n, ¬ may u.write n → c.disk n = d0 n)
    (d : Does z c.s k' x' m')
    (rest : ∀ t, At_ z t k' x' m' → Leads u d0 v blocks { c with s := t })
    (q : k ≠ 16 ∧ k' ≠ 16 ∧ k' ≠ 117 ∧ k' ≠ 119 ∧ k' < 0x100000 := by omega) :
    Leads u d0 v blocks c := by
  obtain ⟨t, st, a, _⟩ := d
  have ne := ours_ne ours
  have nd : ∀ a ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM c.s a := fun a ha => by
    have e : ∀ b, ip k ≠ b → ¬ atM c.s b := fun b n at_ =>
      n (Option.some.inj (h.here.symm.trans at_.1))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact e _ ne.1
    · exact e _ ne.2.1
    · exact e _ ne.2.2.1
  have notrun : ¬ atM c.s image.run := fun at_ =>
    ne.2.2.2.1 (Option.some.inj (h.here.symm.trans at_.1))
  have quiet : ip k' ≠ image.run ∧ ip k' ≠ image.stop ∧ ip k' ≠ image.killed := by
    have e := ip_toNat k' q.2.2.2.2
    have b : image.run.toNat = 0x80000000 + 4 * 16 ∧ image.stop.toNat = 0x80000000 + 4 * 117 ∧
        image.killed.toNat = 0x80000000 + 4 * 119 := by decide +kernel
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] at e <;> omega
  refine .step c t (priv_of_own h.own) (fun y hy => ?_) (priv_of_own a.own) (quiet_at a.here quiet)
    (rest t a)
  obtain ⟨round, e, _, keeps⟩ := only_next h.own st nd hy
  rw [keeps notrun] at e
  exact e

/-- from `finish`: the exit status goes to QEMU's test device, and the kernel spins -/
theorem leads_finish {v blocks u d0} {c : Mc} {z : St} {x m} (h : At_ z c.s 122 x m) (code : Code_ m)
    (disk : ∀ n, ¬ may u.write n → c.disk n = d0 n) :
    Leads u d0 v blocks c := by
  have ours : ∀ k, 122 ≤ k → k < 132 → Ours k := fun k a b => by unfold Ours; omega
  refine lead h (ours 122 (by omega) (by omega)) disk
    (i_lui h code (by decide) 5#5 256#20 (W 122 dec_001002b7) 0x100000#64 (by decide +kernel))
    (fun s1 h1 => ?_)
  refine lead h1 (ours 123 (by omega) (by omega)) disk
    (i_lui h1 code (by decide) 6#5 5#20 (W 123 dec_00005337) _ rfl) (fun s2 h2 => ?_)
  refine lead h2 (ours 124 (by omega) (by omega)) disk
    (i_addiw h2 code (by decide) 6#5 6#5 1365#12 (W 124 dec_5553031b) _ rfl) (fun s3 h3 => ?_)
  /- the store, from instruction 130 -/
  have last : ∀ (c' : Mc) (y : Fin 32 → BitVec 64), c'.disk = c.disk → At_ z c'.s 130 y m →
      y 5 = 0x100000#64 → Leads u d0 v blocks c' := by
    intro c' y same h4 five
    have dk : ∀ n, ¬ may u.write n → c'.disk n = d0 n := fun n w => by rw [same]; exact disk n w
    refine lead h4 (ours 130 (by omega) (by omega)) dk
      (i_mem h4 code (by decide) (W 130 dec_0062a023) (Proven.storeBytes m 0x100000
        [(y 6).extractLsb' 0 8, (y 6).extractLsb' 8 8, (y 6).extractLsb' 16 8,
          (y 6).extractLsb' 24 8]) (fun uu mm mh e => by
        have pmp : PmpFree uu 0x100000#64 4 (.Store .Data) := by
          rw [e]; exact free_next h4.own _ _ _ _ (by decide)
        have := exec_sw_exit mh 0#12 6#5 5#5 (by
          show xval uu.regs 5 + _ = _
          rw [e, next_x, h4.x, five]; decide +kernel) pmp
        have six : xval uu.regs (6#5 : BitVec 5).toFin = y 6 := by
          show xval uu.regs 6 = _
          rw [e, next_x, h4.x]
        have um : uu.mem = m := by rw [e]; exact h4.mem
        rwa [six, um] at this)
        (fun mm _ E t1 => ⟨E, .sw_exit 0#12 6#5 5#5 (by
          show xval (next c'.s (ip 130)).regs 5 + _ = _
          rw [next_x, h4.x, five]; decide +kernel) (free_next h4.own _ _ _ _ (by decide)) (.inr t1)
          (.inr t1), t1⟩)) (fun s5 h5 => ?_)
    refine .done _ (⟨⟨z, _, _, h5, code_same code (fun a a1 a2 => ?_)⟩, dk⟩)
    exact storeBytes_out _ _ _ _ (by simp; omega)
  have y0 : set (set (set x (5#5).toFin 0x100000#64) (6#5).toFin
      (sign_extend (m := 64) ((5#20 : BitVec 20) ++ (0#12 : BitVec 12)))) (6#5).toFin
      (sign_extend (m := 64) ((set (set x (5#5).toFin 0x100000#64) (6#5).toFin
        (sign_extend (m := 64) ((5#20 : BitVec 20) ++ (0#12 : BitVec 12))) (6#5).toFin +
        sign_extend (m := 64) (1365#12)).truncate 32)) 0 = 0#64 := by
    have : x 0 = 0#64 := (h.x 0).symm
    simp [Kernel.set, this]
  by_cases zero : x 10 = 0#64
  · refine lead h3 (ours 125 (by omega) (by omega)) disk
      (i_taken h3 code 10#5 0#5 20#13 .BEQ (W 125 dec_00050a63) 130 (by decide +kernel)
        (by decide +kernel) (by
          show (_ == _) = true
          rw [show (0#5 : BitVec 5).toFin = (0 : Fin 32) from rfl, y0,
            show (10#5 : BitVec 5).toFin = (10 : Fin 32) from rfl]
          simp [Kernel.set, zero])) (fun s4 h4 => ?_)
    exact last _ _ rfl h4 (by simp [Kernel.set])
  · refine lead h3 (ours 125 (by omega) (by omega)) disk
      (i_untaken h3 code (by decide) 10#5 0#5 20#13 .BEQ (W 125 dec_00050a63) (by decide +kernel)
        (by
          show (_ == _) = false
          rw [show (0#5 : BitVec 5).toFin = (0 : Fin 32) from rfl, y0,
            show (10#5 : BitVec 5).toFin = (10 : Fin 32) from rfl]
          simp [Kernel.set, zero])) (fun s4 h4 => ?_)
    refine lead h4 (ours 126 (by omega) (by omega)) disk
      (i_slli h4 code (by decide) 10#5 10#5 16#6 (W 126 dec_01051513) _ rfl) (fun s5 h5 => ?_)
    refine lead h5 (ours 127 (by omega) (by omega)) disk
      (i_lui h5 code (by decide) 6#5 3#20 (W 127 dec_00003337) _ rfl) (fun s6 h6 => ?_)
    refine lead h6 (ours 128 (by omega) (by omega)) disk
      (i_addiw h6 code (by decide) 6#5 6#5 819#12 (W 128 dec_3333031b) _ rfl) (fun s7 h7 => ?_)
    refine lead h7 (ours 129 (by omega) (by omega)) disk
      (i_or h7 code (by decide) 6#5 6#5 10#5 (W 129 dec_00a36333) _ rfl) (fun s8 h8 => ?_)
    exact last _ _ rfl h8 (by simp [Kernel.set])

/-- a run that ends, at `stop` or `killed`, leaves QEMU safely -/
theorem leads_ending {v blocks u d0 z0 c k} (e : Ending u d0 z0 c k) :
    Leads u d0 v blocks c := by
  obtain ⟨z, x, m, h, code, s0, ram⟩ := e.at_
  have which := e.which
  rcases which with rfl | rfl
  · have w : Word m 0x80100078 (wordAt m 0x80100078).toBitVec := fun i hi => by
      rw [wordAt_byte _ _ _ hi]
      have := ram (0x80100078 + i) (by omega) (by omega)
      obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 this
      unfold byteAt; rw [e]; rfl
    refine lead h (by unfold Ours; omega) e.disk
      (i_ld h code (by decide) 10#5 8#5 80#12 (W 117 dec_05043503) 0x80100078#64 _
        (by show x 8 + _ = _; rw [s0]; decide +kernel) (by decide) (by decide) (by decide) w)
      (fun s1 h1 => ?_)
    refine lead h1 (by unfold Ours; omega) e.disk
      (i_jal h1 code (by decide) 0#5 16#21 (W 118 dec_0100006f) 122 (by decide +kernel)
        (by decide +kernel)) (fun s2 h2 => ?_)
    exact leads_finish h2 code e.disk
  · refine lead h (by unfold Ours; omega) e.disk
      (i_addi h code (by decide) 10#5 10#5 100#12 (W 119 dec_06450513) _ rfl) (fun s1 h1 => ?_)
    refine lead h1 (by unfold Ours; omega) e.disk
      (i_jal h1 code (by decide) 0#5 8#21 (W 120 dec_0080006f) 122 (by decide +kernel)
        (by decide +kernel)) (fun s2 h2 => ?_)
    exact leads_finish h2 code e.disk

/-- the jump to itself stays -/
theorem spin_stays {v blocks u d0} {c : Mc} (h : Spin u d0 c) :
    c.s.regs.get? .cur_privilege = some .Machine ∧ ¬ Arrived image c.s ∧
      ∀ y, Step image v blocks c y → Spin u d0 y ∧ y.out = c.out := by
  obtain ⟨z, x, m, h1, code⟩ := h.at_
  have d := i_jal h1 code (by decide) 0#5 0#21 (W 131 dec_0000006f) 131
    (by decide +kernel) (by decide +kernel)
  obtain ⟨t, st, a, _⟩ := d
  have ne := ours_ne (k := 131) (by unfold Ours; omega)
  have nd : ∀ a ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM c.s a := fun a ha => by
    have e : ∀ b, ip 131 ≠ b → ¬ atM c.s b := fun b n at_ =>
      n (Option.some.inj (h1.here.symm.trans at_.1))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact e _ ne.1
    · exact e _ ne.2.1
    · exact e _ ne.2.2.1
  have notrun : ¬ atM c.s image.run := fun at_ =>
    ne.2.2.2.1 (Option.some.inj (h1.here.symm.trans at_.1))
  have quiet : ip 131 ≠ image.run ∧ ip 131 ≠ image.stop ∧ ip 131 ≠ image.killed := by decide +kernel
  refine ⟨priv_of_own h1.own, quiet_at h1.here quiet, fun y hy => ?_⟩
  obtain ⟨round, e, _, keeps⟩ := only_next h1.own st nd hy
  rw [keeps notrun] at e
  subst e
  exact ⟨⟨⟨z, _, _, a, code⟩, h.disk⟩, rfl⟩

/-- while it spins, nothing happens that counts -/
theorem ran_spin {v blocks u d0} {c y : Mc} {l : List (Option Tick)} (h : Spin u d0 c)
    (r : Ran (Step image v blocks) c l y) :
    l = [] ∧ Spin u d0 y ∧ y.out = c.out := by
  induction r with
  | here => exact ⟨rfl, h, rfl⟩
  | instr _ user _ ih => exact absurd user (not_user_of_priv (spin_stays (v := v)
      (blocks := blocks) ih.2.1).1)
  | wait _ user _ ih => exact absurd user (not_user_of_priv (spin_stays (v := v)
      (blocks := blocks) ih.2.1).1)
  | time _ _ user ih => exact absurd user (not_user_of_priv (spin_stays (v := v)
      (blocks := blocks) ih.2.1).1)
  | system _ _ st ih =>
    have n := (spin_stays ih.2.1).2.2 _ st
    exact ⟨ih.1, n.1, n.2.trans ih.2.2⟩

theorem ran_leads {v blocks u d0} {c : Mc} (h : Leads u d0 v blocks c) :
    ∀ l y, Ran (Step image v blocks) c l y →
      y.out = c.out ∧ (Arrived image y.s → y = c ∧ l = []) := by
  induction h with
  | done c spin =>
    intro l y r
    obtain ⟨_, s, o⟩ := ran_spin spin r
    exact ⟨o, fun a => absurd a (spin_stays (v := v) (blocks := blocks) s).2.1⟩
  | step c t priv only _ quiet _ ih =>
    intro l y r
    rcases r.head (not_user_of_priv priv) with ⟨rfl, rfl⟩ | ⟨s, st, rest⟩
    · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · rw [only s st] at rest
      obtain ⟨o, a⟩ := ih _ _ rest
      refine ⟨o, fun h => ?_⟩
      obtain ⟨rfl, _⟩ := a h
      exact absurd h quiet

end Restricted.Kernel
