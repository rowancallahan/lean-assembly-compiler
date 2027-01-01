/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- One lemma for each kind of instruction that the kernel uses after the trap. -/
import Restricted.KernelTrip
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

set_option maxRecDepth 1000000

namespace Restricted.Kernel
open Proven (xval xset)
open Box

/-- the system's code is in `m` -/
def Code_ (m : Bytes) : Prop := ∀ c ∈ image.code, m[c.1]? = some c.2

/-- the kernel at its `k`-th instruction; all but pc, the x registers and memory is as in `z` -/
structure At_ (z s : St) (k : Nat) (x : Fin 32 → BitVec 64) (m : Bytes) : Prop where
  here : s.regs.get? .PC = some (ip k)
  own : Own s
  x : ∀ j, xval s.regs j = x j
  mem : s.mem = m
  same : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
    r ≠ .minstret_increment → s.regs.get? r = z.regs.get? r

/-- what is needed to name the instruction at `k` -/
structure Word_ (k : Nat) (w : BitVec 32) (i : instruction) : Prop where
  word : kernelText[k]? = some w
  decode : ∀ u m, Mach u m → ext_decode w u = .ok i u
  plain : is_lpad_instruction i = false
  long : isRVC (w.setWidth 16) = false

theorem At_.at_ {z s k x m w i} (h : At_ z s k x m) (c : Code_ m) (n : Word_ k w i) :
    At s (ip k) w i :=
  atk h.own (fun p hp => by rw [h.mem]; exact c p hp) k h.here w n.word i n.decode n.plain n.long

/-- one instruction was done -/
def Does (z s : St) (k' : Nat) (x' : Fin 32 → BitVec 64) (m' : Bytes) : Prop :=
  ∃ t, try_step 0 false s = .ok false t ∧ At_ z t k' x' m' ∧ ClockSteps.Known s

theorem does_of {z s t : St} {k k' x m x' m'} (h : At_ z s k x m)
    (st : try_step 0 false s = .ok false t) (a : After s t (ip k') x' m') : Does z s k' x' m' :=
  ⟨t, st, ⟨a.pc, a.own, a.x, a.mem, fun r c1 c2 c3 c4 c5 =>
    (a.frame r c1 c2 c3 c4 c5 c2).trans (h.same r c1 c2 c3 c4 c5)⟩, a.was⟩

section
variable {z s : St} {k : Nat} {x : Fin 32 → BitVec 64} {m : Bytes} {w : BitVec 32}

private theorem nx {u : St} (h : At_ z s k x m) (e : u = next s (ip k)) (j : Fin 32) :
    xval u.regs j = x j := by rw [e, next_x]; exact h.x j
private theorem nm {u : St} (h : At_ z s k x m) (e : u = next s (ip k)) : u.mem = m := by
  rw [e]; exact h.mem
private theorem npc_ {u : St} (h : At_ z s k x m) (e : u = next s (ip k)) :
    u.regs.get? .PC = some (ip k) := by rw [e, next_pc]; exact h.here
private theorem nnpc {u : St} (hk : k < 0x100000) (e : u = next s (ip k)) :
    u.regs.get? .nextPC = some (ip (k + 1)) := by rw [e, next_npc, pc_plus k hk]

/-- writes one register -/
theorem i_reg (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) {i} (n : Word_ k w i)
    (rd : Fin 32) (v : BitVec 64)
    (exec : ∀ u mm, Mach u mm → u = next s (ip k) →
      execute i u = .ok (.Retire_Success ()) { u with regs := xset u.regs rd v })
    (rdy : RdyK i s (ip k) := by kready) :
    Does z s (k + 1) (set x rd v) m := by
  obtain ⟨t, st, a⟩ := step_reg h.own (h.at_ c n) rd v exec rdy
  rw [pc_plus k hk, show xval s.regs = x from funext h.x, h.mem] at a
  exact does_of h st a

theorem i_addi (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_I (.ITYPE (imm, Restricted.reg r1, Restricted.reg rd, .ADDI))))
    (v : BitVec 64) (hv : x r1.toFin + sign_extend (m := 64) imm = v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_addi hm imm r1 rd
    rwa [nx h e, hv] at this)

theorem i_addiw (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_A (.ADDIW (imm, Restricted.reg r1, Restricted.reg rd))))
    (v : BitVec 64)
    (hv : sign_extend (m := 64) ((x r1.toFin + sign_extend (m := 64) imm).truncate 32) = v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_addiw hm imm r1 rd
    rwa [nx h e, hv] at this)

theorem i_slli (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 : BitVec 5)
    (sh : BitVec 6) (n : Word_ k w (.Make_instruction_S (.SHIFTIOP (sh, Restricted.reg r1, Restricted.reg rd, .SLLI))))
    (v : BitVec 64) (hv : x r1.toFin <<< sh.toNat = v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_slli hm sh r1 rd
    rwa [nx h e, hv] at this)

theorem i_add (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 r2 : BitVec 5)
    (n : Word_ k w (.Make_instruction_R (.RTYPE (Restricted.reg r2, Restricted.reg r1, Restricted.reg rd, .ADD))))
    (v : BitVec 64) (hv : x r1.toFin + x r2.toFin = v) : Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_add hm r2 r1 rd
    rwa [nx h e, nx h e, hv] at this)

theorem i_sub (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 r2 : BitVec 5)
    (n : Word_ k w (.Make_instruction_R (.RTYPE (Restricted.reg r2, Restricted.reg r1, Restricted.reg rd, .SUB))))
    (v : BitVec 64) (hv : x r1.toFin - x r2.toFin = v) : Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_sub hm r2 r1 rd
    rwa [nx h e, nx h e, hv] at this)

theorem i_or (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 r2 : BitVec 5)
    (n : Word_ k w (.Make_instruction_R (.RTYPE (Restricted.reg r2, Restricted.reg r1, Restricted.reg rd, .OR))))
    (v : BitVec 64) (hv : x r1.toFin ||| x r2.toFin = v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_or hm r2 r1 rd
    rwa [nx h e, nx h e, hv] at this)

theorem i_lui (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd : BitVec 5)
    (imm : BitVec 20) (n : Word_ k w (.Make_instruction_U (.UTYPE (imm, Restricted.reg rd, .LUI))))
    (v : BitVec 64) (hv : sign_extend (m := 64) (imm ++ (0#12 : BitVec 12)) = v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_lui hm imm rd
    rwa [hv] at this)

theorem i_auipc (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd : BitVec 5)
    (imm : BitVec 20) (n : Word_ k w (.Make_instruction_U (.UTYPE (imm, Restricted.reg rd, .AUIPC))))
    (v : BitVec 64) (hv : ip k + sign_extend (m := 64) (imm ++ (0#12 : BitVec 12)) = v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg h c hk n _ _ (fun u mm hm e => by
    have := exec_auipc hm imm rd (ip k) (npc_ h e)
    rwa [hv] at this)
    (fun mm _ E t1 => ⟨E, .auipc _ _ (ip k) (by rw [next_pc]; exact h.here), t1⟩)

/-- `jal`, `j` (rd = 0) -/
theorem i_jal (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd : BitVec 5)
    (imm : BitVec 21) (n : Word_ k w (.Make_instruction_J (.JAL (imm, Restricted.reg rd)))) (k' : Nat)
    (hv : ip k + sign_extend (m := 64) imm = ip k') (al : (ip k').toNat % 4 = 0) :
    Does z s k' (set x rd.toFin (ip (k + 1))) m := by
  obtain ⟨t, st, a⟩ := step_jump h.own (h.at_ c n) (ip k') rd.toFin (ip (k + 1))
    (fun u mm hm e => by
      have := exec_jal hm imm rd (ip k) (ip (k + 1)) (npc_ h e) (nnpc hk e) (by rw [hv]; exact al)
      rwa [hv] at this)
    (fun mm _ E t1 => ⟨E, .jal _ _ (ip k) (ip (k + 1)) (by rw [next_pc]; exact h.here)
      (nnpc hk rfl) (by rw [hv]; exact al), t1⟩)
  rw [show xval s.regs = x from funext h.x, h.mem] at a
  exact does_of h st a

/-- `jalr`, `ret` (rd = 0) -/
theorem i_jalr (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_J (.JALR (imm, Restricted.reg r1, Restricted.reg rd))))
    (k' : Nat) (hv : x r1.toFin + sign_extend (m := 64) imm = ip k') (al : (ip k').toNat % 4 = 0) :
    Does z s k' (set x rd.toFin (ip (k + 1))) m := by
  obtain ⟨t, st, a⟩ := step_jump h.own (h.at_ c n) (ip k') rd.toFin (ip (k + 1))
    (fun u mm hm e => exec_jalr_link hm imm r1 rd (ip k') (ip (k + 1))
      (by rw [nx h e]; exact hv) al (nnpc hk e))
    (fun mm _ E t1 => ⟨E, .jalr imm r1 rd (ip k') (ip (k + 1))
      (by rw [nx h rfl]; exact hv) (.inr t1) al (nnpc hk rfl), t1⟩)
  rw [show xval s.regs = x from funext h.x, h.mem] at a
  exact does_of h st a

/-- a branch that is taken -/
theorem i_taken (h : At_ z s k x m) (c : Code_ m) (r1 r2 : BitVec 5) (imm : BitVec 13) (op : bop)
    (n : Word_ k w (.Make_instruction_B (.BTYPE (imm, Restricted.reg r2, Restricted.reg r1, op)))) (k' : Nat)
    (hv : ip k + sign_extend (m := 64) imm = ip k') (al : (ip k').toNat % 4 = 0)
    (yes : taken op (x r1.toFin) (x r2.toFin) = true) : Does z s k' x m := by
  obtain ⟨t, st, a⟩ := step_jump h.own (h.at_ c n) (ip k') 0 0 (fun u mm hm e => by
    have := exec_branch hm imm r2 r1 op (ip k) (npc_ h e) (by rw [hv]; exact al)
    rw [nx h e, nx h e, yes, hv] at this
    simpa [xset] using this)
    (fun mm _ E t1 => ⟨E, .branch _ _ _ _ (ip k) (by rw [next_pc]; exact h.here)
      (by rw [hv]; exact al) (.inr t1) (.inr t1), t1⟩)
  have e : set (xval s.regs) 0 0 = x := by
    funext j; unfold set
    rw [if_neg (by rintro ⟨a, b⟩; exact b a)]; exact h.x j
  rw [e, h.mem] at a
  exact does_of h st a

theorem i_untaken (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (r1 r2 : BitVec 5)
    (imm : BitVec 13) (op : bop)
    (n : Word_ k w (.Make_instruction_B (.BTYPE (imm, Restricted.reg r2, Restricted.reg r1, op))))
    (al : (ip k + sign_extend (m := 64) imm).toNat % 4 = 0)
    (no : taken op (x r1.toFin) (x r2.toFin) = false) : Does z s (k + 1) x m := by
  obtain ⟨t, st, a⟩ := step_untaken h.own (h.at_ c n) h.here al (by rw [h.x, h.x]; exact no)
    (fun mm _ E t1 => ⟨E, .branch _ _ _ _ (ip k) (by rw [next_pc]; exact h.here) al (.inr t1)
      (.inr t1), t1⟩)
  rw [pc_plus k hk, show xval s.regs = x from funext h.x, h.mem] at a
  exact does_of h st a

theorem i_ld (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_L (.LOAD (imm, Restricted.reg r1, Restricted.reg rd, false, 8))))
    (a v : BitVec 64) (ha : x r1.toFin + imm.signExtend 64 = a) (al : a.toNat % 8 = 0)
    (low : 0x80000000 ≤ a.toNat) (top : a.toNat + 8 ≤ 0x100000000) (hm : Word m a.toNat v) :
    Does z s (k + 1) (set x rd.toFin v) m :=
  i_reg (rdy := fun mm _ E t1 => ⟨E, .ld imm r1 rd a v (by rw [nx h rfl]; exact ha)
      ⟨al, low, top, free_next h.own _ _ _ _ (by decide)⟩
      (fun i hi => by rw [nm h rfl]; exact hm i hi) (.inr t1), t1⟩) h c hk n _ _ (fun u mm mh e => by
    have pmp : PmpFree u a 8 (.Load .Data) := by
      rw [e]; exact free_next h.own _ _ _ _ (by decide)
    have um := nm h e
    have b : ∀ i < 8, u.mem[a.toNat + i]? = some (v.extractLsb' (8 * i) 8) := fun i hi => by
      rw [um]; exact hm i hi
    exact exec_ld mh imm r1 rd a v (by rw [nx h e]; exact ha) ⟨al, low, top, pmp⟩
      (b 0 (by decide)) (b 1 (by decide)) (b 2 (by decide)) (b 3 (by decide))
      (b 4 (by decide)) (b 5 (by decide)) (b 6 (by decide)) (b 7 (by decide)))

theorem i_lbu (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (rd r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_L (.LOAD (imm, Restricted.reg r1, Restricted.reg rd, true, 1))))
    (a : BitVec 64) (b : BitVec 8) (ha : x r1.toFin + imm.signExtend 64 = a)
    (low : 0x80000000 ≤ a.toNat) (top : a.toNat + 1 ≤ 0x100000000) (hm : m[a.toNat]? = some b) :
    Does z s (k + 1) (set x rd.toFin (b.setWidth 64)) m :=
  i_reg (rdy := fun mm _ E t1 => ⟨E, .lbu imm r1 rd a b (by rw [nx h rfl]; exact ha)
      ⟨low, top, free_next h.own _ _ _ _ (by decide)⟩ (by rw [nm h rfl]; exact hm) (.inr t1), t1⟩)
    h c hk n _ _ (fun u mm mh e => by
    have pmp : PmpFree u a 1 (.Load .Data) := by
      rw [e]; exact free_next h.own _ _ _ _ (by decide)
    exact exec_lbu mh imm r1 rd a b (by rw [nx h e]; exact ha) ⟨low, top, pmp⟩
      (by rw [nm h e]; exact hm))

theorem i_mem (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) {i} (n : Word_ k w i)
    (m' : Bytes) (exec : ∀ u mm, Mach u mm → u = next s (ip k) →
      execute i u = .ok (.Retire_Success ()) { u with mem := m' })
    (rdy : RdyK i s (ip k) := by kready) : Does z s (k + 1) x m' := by
  obtain ⟨t, st, a⟩ := step_mem h.own (h.at_ c n) m' exec rdy
  rw [pc_plus k hk, show xval s.regs = x from funext h.x] at a
  exact does_of h st a

theorem i_sd (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (r2 r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_S (.STORE (imm, .Regidx r2, .Regidx r1, 8))))
    (a : BitVec 64) (ha : x r1.toFin + imm.signExtend 64 = a) (al : a.toNat % 8 = 0)
    (low : 0x80000000 ≤ a.toNat) (top : a.toNat + 8 ≤ 0x100000000) :
    Does z s (k + 1) x (put8 m a.toNat (x r2.toFin)) :=
  i_mem (rdy := fun mm _ E t1 => ⟨E, .sd imm r2 r1 a (by rw [nx h rfl]; exact ha)
      ⟨al, low, top, free_next h.own _ _ _ _ (by decide)⟩ (.inr t1) (.inr t1), t1⟩)
    h c hk n _ (fun u mm mh e => by
    have pmp : PmpFree u a 8 (.Store .Data) := by
      rw [e]; exact free_next h.own _ _ _ _ (by decide)
    have := exec_sd mh imm r2 r1 a (by rw [nx h e]; exact ha) ⟨al, low, top, pmp⟩
    rw [nx h e, nm h e] at this
    unfold put8
    simpa using this)

theorem i_sb (h : At_ z s k x m) (c : Code_ m) (hk : k < 0x100000) (r2 r1 : BitVec 5)
    (imm : BitVec 12) (n : Word_ k w (.Make_instruction_S (.STORE (imm, Restricted.reg r2, Restricted.reg r1, 1))))
    (a : BitVec 64) (ha : x r1.toFin + imm.signExtend 64 = a)
    (low : 0x80000000 ≤ a.toNat) (top : a.toNat + 1 ≤ 0x100000000) :
    Does z s (k + 1) x (m.insert a.toNat ((x r2.toFin).setWidth 8)) :=
  i_mem (rdy := fun mm _ E t1 => ⟨E, .sb imm r2 r1 a (by rw [nx h rfl]; exact ha)
      ⟨low, top, free_next h.own _ _ _ _ (by decide)⟩ (.inr t1) (.inr t1), t1⟩)
    h c hk n _ (fun u mm mh e => by
    have pmp : PmpFree u a 1 (.Store .Data) := by
      rw [e]; exact free_next h.own _ _ _ _ (by decide)
    have := exec_sb mh imm r2 r1 a (by rw [nx h e]; exact ha) ⟨low, top, pmp⟩
    rwa [nx h e, nm h e] at this)

end

/- Which addresses are instructions of the kernel, and not a driver's or the top of the loop. -/
theorem ip_toNat (k : Nat) (h : k < 0x100000) : (ip k).toNat = 0x80000000 + 4 * k := by
  unfold ip; rw [BitVec.toNat_ofNat]; omega

def Ours (k : Nat) : Prop := 16 < k ∧ k < 132 ∧ k ≠ 121 ∧ k ≠ 27

theorem known_ours {k : Nat} (h : Ours k) : Known (ip k) := by
  have e := ip_toNat k (by unfold Ours at h; omega)
  unfold Ours at h; unfold Known; omega

theorem ours_nb {k : Nat} (h : Ours k) : ¬ InBoxText (ip k) := by
  unfold Ours at h
  have := ip_toNat k (by omega)
  unfold InBoxText; omega

theorem ours_ne {k : Nat} (h : Ours k) : ip k ≠ image.blkInit ∧ ip k ≠ image.blkIo ∧
    ip k ≠ image.putn ∧ ip k ≠ image.run ∧ ip k ≠ image.panic ∧ ip k ≠ ip 27 := by
  have e := ip_toNat k (by unfold Ours at h; omega)
  have a : image.blkInit.toNat = 0x800017cc ∧ image.blkIo.toNat = 0x800018a8 ∧
      image.putn.toNat = 0x800017a0 ∧ image.run.toNat = 0x80000040 ∧
      image.panic.toNat = 0x800001e4 := by decide +kernel
  unfold Ours at h
  have t := ip_toNat 27 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro c <;> rw [c] at e <;> omega

/-- one instruction of ours, then the rest -/
theorem go {v blocks u d0} {P : Mc → Prop} {c : Mc} {z : St} {k k' x m x' m'}
    (h : At_ z c.s k x m) (ours : Ours k) (disk : ∀ n, ¬ may u.write n → c.disk n = d0 n)
    (d : Does z c.s k' x' m')
    (rest : ∀ t, At_ z t k' x' m' →
      Until image v blocks (Good image v blocks u d0) P { c with s := t }) :
    Until image v blocks (Good image v blocks u d0) P c := by
  obtain ⟨t, st, a, kn⟩ := d
  have n := ours_ne ours
  have no : ∀ d, ip k ≠ d → ¬ atM c.s d := fun d ne at_ =>
    ne (Option.some.inj (h.here.symm.trans at_.1))
  have nd : ∀ d ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM c.s d := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact no _ n.1
    · exact no _ n.2.1
    · exact no _ n.2.2.1
  refine .step c ⟨disk, no _ n.2.2.2.2.1, fun _ => ⟨_, Step.cpu c t ⟨0, false, false, st⟩ nd c.round
    (fun a => absurd a (no _ n.2.2.2.1)) (fun _ => rfl)⟩, not_back h.here n.2.2.2.2.2⟩
    (here_own h.own h.here (known_ours ours) (fun _ => kn) (ours_nb ours)) fun y hy => ?_
  obtain ⟨round, e, _, keeps⟩ := only_next h.own st nd hy
  rw [keeps (no _ n.2.2.2.1)] at e
  subst e
  exact rest t a

/-- one instruction of ours, then the rest, for any closed claim -/
theorem go' {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {c : Mc} {z : St}
    {k k' x m x' m'} (h : At_ z c.s k x m) (ours : Ours k)
    (disk : ∀ n, ¬ may u.write n → c.disk n = d0 n) (d : Does z c.s k' x' m')
    (rest : ∀ t, At_ z t k' x' m' → G { c with s := t })
    (quiet : k ≠ 16 ∧ k ≠ 117 ∧ k ≠ 119 := by omega) : G c := by
  obtain ⟨t, st, a, kn⟩ := d
  have ne := ours_ne ours
  have kb : k < 0x100000 := by unfold Ours at ours; omega
  have no : ∀ b, ip k ≠ b → ¬ atM c.s b := fun b n at_ =>
    n (Option.some.inj (h.here.symm.trans at_.1))
  have nd : ∀ a ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM c.s a := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact no _ ne.1
    · exact no _ ne.2.1
    · exact no _ ne.2.2.1
  have notrun := no _ ne.2.2.2.1
  have arrive : ip k ≠ image.run ∧ ip k ≠ image.stop ∧ ip k ≠ image.killed := by
    have e := ip_toNat k kb
    have a : image.stop.toNat = 0x80000000 + 4 * 117 ∧
        image.killed.toNat = 0x80000000 + 4 * 119 := by decide +kernel
    refine ⟨ne.2.2.2.1, fun q => ?_, fun q => ?_⟩ <;> rw [q] at e <;> omega
  have next : ∃ y, Step image v blocks c y := ⟨_, Step.cpu c t ⟨0, false, false, st⟩ nd c.round
    (fun h => absurd h notrun) (fun _ => rfl)⟩
  refine hG c ⟨disk, no _ ne.2.2.2.2.1, fun _ => next, not_back h.here ne.2.2.2.2.2⟩
    (here_own h.own h.here (known_ours ours) (fun _ => kn) (ours_nb ours)) (quiet_at h.here arrive) next (fun y hy => ?_)
  obtain ⟨round, e, _, keeps⟩ := only_next h.own st nd hy
  rw [keeps notrun] at e
  subst e
  exact rest t a

/-- the same for a step at any address of ours, with the clause about `Trapped` given -/
theorem adv' {v blocks u d0} {G : Mc → Prop} (hG : Closed v blocks u d0 G) {c : Mc} {t : St}
    {p : BitVec 64} {b : Bool} (own : Own c.s) (here : c.s.regs.get? .PC = some p)
    (st : try_step 0 false c.s = .ok b t)
    (ne : p ≠ image.blkInit ∧ p ≠ image.blkIo ∧ p ≠ image.putn ∧ p ≠ image.run ∧ p ≠ image.panic)
    (quiet : p ≠ image.stop ∧ p ≠ image.killed) (mark : atM c.s (ip 27) → Trapped u c.s)
    (disk : ∀ n, ¬ may u.write n → c.disk n = d0 n) (rest : G { c with s := t })
    (known : Known p := by decide +kernel)
    (kn : p ∉ driverAt → ClockSteps.Known c.s := by known_now)
    (nb : ¬ InBoxText p := by decide +kernel) : G c := by
  have no : ∀ b, p ≠ b → ¬ atM c.s b := fun b n at_ =>
    n (Option.some.inj (here.symm.trans at_.1))
  have nd : ∀ a ∈ [image.blkInit, image.blkIo, image.putn], ¬ atM c.s a := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact no _ ne.1
    · exact no _ ne.2.1
    · exact no _ ne.2.2.1
  have notrun := no _ ne.2.2.2.1
  have next : ∃ y, Step image v blocks c y := ⟨_, Step.cpu c t ⟨0, false, b, st⟩ nd c.round
    (fun h => absurd h notrun) (fun _ => rfl)⟩
  refine hG c ⟨disk, no _ ne.2.2.2.2, fun _ => next, mark⟩ (here_own own here known kn nb)
    (quiet_at here ⟨ne.2.2.2.1, quiet.1, quiet.2⟩) next (fun y hy => ?_)
  obtain ⟨round, e, _, keeps⟩ := only_next own st nd hy
  rw [keeps notrun] at e
  subst e
  exact rest

end Restricted.Kernel
