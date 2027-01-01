/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The three contracts with `mtime`, `mcycle`, `mip` left out of `csr`, from the same lines, between
the two states as dumped (no clock set back). The contracts below are a proposal: copies of those of
Restricted/Kernel.lean with that one clause weaker. Nothing else of Restricted uses them. -/
import Claim

namespace Real
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc)

set_option maxRecDepth 100000

/-- the registers that a driver call may change besides those of the calling convention -/
def timed : List Register := [.mtime, .mcycle, .mip]

def Kept (s s' : St) : Prop := ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC → r ≠ .minstret →
  r ≠ .minstret_increment → r ∉ timed → s'.regs.get? r = s.regs.get? r

structure Returns2 (s s' : St) : Prop where
  back : pc s' = some (reg s 1)
  saved : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27], reg s' j = reg s j
  csr : Kept s s'
  there : ∀ r, s.regs.contains r = true → s'.regs.contains r = true
  bytes : ∀ a : Nat, (s.mem[a]?).isSome = true → (s'.mem[a]?).isSome = true

structure InitDoes2 (I : Image) (blocks : UInt64) (x y : Mc) : Prop where
  ret : ∀ j ∈ [(2 : Fin 32), 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26], reg y.s j = reg x.s j
  back : pc y.s = some (reg x.s 1)
  csr : Kept x.s y.s
  there : ∀ r, x.s.regs.contains r = true → y.s.regs.contains r = true
  bytes : ∀ a : Nat, (x.s.mem[a]?).isSome = true → (y.s.mem[a]?).isSome = true
  blocks : (reg y.s 27).toNat = blocks.toNat
  mem : SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat)]
  rest : y.disk = x.disk ∧ y.out = x.out ∧ y.round = x.round

structure IoGives2 (I : Image) (v : Driver) (x y : Mc) : Prop where
  ret : Returns2 x.s y.s
  read : reg x.s 10 = 0 →
    y.disk = x.disk ∧
    SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat),
      (I.blockbuf.toNat, I.blockbuf.toNat + 512)] ∧
    match v.read (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 with
    | some b => reg y.s 10 = 0 ∧ Holds y.s I.blockbuf.toNat b.toList
    | none => reg y.s 10 ≠ 0
  write : reg x.s 10 ≠ 0 →
    SameOutside x.s y.s [(I.queue.toNat, I.queueEnd.toNat)] ∧
    ∀ b : Block, Holds x.s I.blockbuf.toNat b.toList →
      let r := v.write (x.round - 1) x.disk (reg x.s 11).toNat.toUInt64 b
      y.disk = r.1 ∧ (reg y.s 10 = 0 ↔ r.2 = true)
  rest : y.out = x.out ∧ y.round = x.round

structure PutDoes2 (x y : Mc) : Prop where
  ret : Returns2 x.s y.s
  mem : y.s.mem = x.s.mem
  out : ∃ l : List UInt8, l.length = (reg x.s 11).toNat ∧ Holds x.s (reg x.s 10).toNat l ∧
    y.out = x.out ++ l
  rest : y.disk = x.disk ∧ y.round = x.round

attribute [local irreducible] base

/-! ## from the state with the clock set back to the state as dumped -/

theorem named_still (a b : Dump) (n : String) (h : clocks.contains n = false) :
    (still a b).named n = b.named n := by
  unfold still Dump.named
  simp only [List.lookup_append, lookup_filter (fun k => clocks.contains k), h, Bool.false_eq_true,
    ite_false, Option.none_or]

theorem get_fold2 (v : Fin 32 → BitVec 64) (r : Register) :
    ∀ (l : List (Fin 32)) (m m' : Proven.Regs), m.get? r = m'.get? r →
      (l.foldl (fun m i => Proven.xset m i (v i)) m).get? r =
      (l.foldl (fun m i => Proven.xset m i (v i)) m').get? r
  | [], _, _, h => h
  | i :: l, m, m', h => by
    refine get_fold2 v r l _ _ ?_
    dsimp only
    unfold Proven.xset
    generalize v i = w
    split <;> first
      | exact h
      | simp only [Std.ExtDHashMap.get?_insert, h]

theorem get_still (a b : Dump) (r : Register) (h : r ∉ timed) :
    (stateOf (still a b)).regs.get? r = (stateOf b).regs.get? r := by
  simp only [timed, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨t, c, p⟩ := h
  refine get_fold2 _ r (List.finRange 32) _ _ ?_
  have e := fun n hn => named_still a b n hn
  have pcs : (still a b).pc = b.pc := rfl
  rw [pcs]
  simp only [Std.ExtDHashMap.get?_insert]
  split
  · rfl
  unfold csrs val
  rw [e "priv" (by decide), e "mstatus" (by decide), e "mie" (by decide), e "mtvec" (by decide),
    e "mepc" (by decide), e "mcause" (by decide), e "mtval" (by decide), e "mscratch" (by decide),
    e "medeleg" (by decide), e "mideleg" (by decide), e "satp" (by decide)]
  simp [Std.ExtDHashMap.get?_insert, Ne.symm t, Ne.symm c, Ne.symm p]

theorem reg_still (a b : Dump) (j : Fin 32) : Kernel.reg (stateOf (still a b)) j = Kernel.reg (stateOf b) j :=
  still_reg a b j

theorem pc_still (a b : Dump) : pc (stateOf (still a b)) = pc (stateOf b) := by
  rw [get_pc, get_pc]; rfl

theorem mem_still (a b : Dump) : (stateOf (still a b)).mem = (stateOf b).mem := rfl
theorem s_mc (d : Dump) : (mc d).s = stateOf d := rfl

attribute [local irreducible] stateOf

theorem kept_of (x : St) (a b : Dump) (h : ∀ r, r ∉ Proven.xregs → r ≠ .PC → r ≠ .nextPC →
    r ≠ .minstret → r ≠ .minstret_increment → (stateOf (still a b)).regs.get? r = x.regs.get? r) :
    Kept x (stateOf b) := fun r h1 h2 h3 h4 h5 t => (get_still a b r t).symm.trans (h r h1 h2 h3 h4 h5)

theorem returns2 (x : St) (a b : Dump) (h : Returns x (stateOf (still a b))) : Returns2 x (stateOf b) :=
  { back := (pc_still a b).symm.trans h.back
    saved := fun j hj => (reg_still a b j).symm.trans (h.saved j hj)
    csr := kept_of x a b h.csr
    there := fun r hr => there_of (still a b) b r (h.there r hr)
    bytes := fun n p => mem_still a b ▸ h.bytes n p }

theorem init_all {p : Places} {I : Image} (of : Of p I) (a b : Dump) (blocks : UInt64)
    (size : blocks.toNat = a.disk.size / 512) (h : All (initLines p a b)) :
    atM (stateOf a) I.blkInit ∧ InitDoes2 I blocks (mc a) (mc b) := by
  obtain ⟨at_, d⟩ := init_is of a b blocks size h
  exact ⟨at_,
    { ret := fun j hj => (reg_still a b j).symm.trans (d.ret j hj)
      back := (pc_still a b).symm.trans d.back
      csr := kept_of _ a b d.csr
      there := fun r hr => there_of (still a b) b r (d.there r hr)
      bytes := fun n p => mem_still a b ▸ d.bytes n p
      blocks := (congrArg BitVec.toNat (reg_still a b 27)).symm.trans d.blocks
      mem := by
        have := d.mem
        unfold SameOutside at this ⊢
        rw [s_mc, mem_still] at this
        exact this
      rest := d.rest }⟩

theorem io_all {p : Places} {I : Image} (of : Of p I) (a b : Dump) (blocks : UInt64)
    (size : blocks.toNat = a.disk.size / 512) (h : All (ioLines p a b)) :
    atM (stateOf a) I.blkIo ∧ Asked blocks (mc a) ∧
      ∃ v : Driver, v.Good ∧ IoGives2 I v (mc a) (mc b) := by
  obtain ⟨at_, asked, v, good, d⟩ := io_is of a b blocks size h
  have x10 := reg_still a b 10
  exact ⟨at_, asked, v, good,
    { ret := returns2 _ a b d.ret
      read := fun r => by
        obtain ⟨dk, same, m⟩ := d.read r
        have same' := same
        unfold SameOutside at same'
        rw [s_mc, mem_still] at same'
        refine ⟨dk, same', ?_⟩
        revert m
        change (match v.read _ _ _ with
          | some c => Kernel.reg (stateOf (still a b)) 10 = 0 ∧ Holds (stateOf (still a b)) _ c.toList
          | none => Kernel.reg (stateOf (still a b)) 10 ≠ 0) → _
        unfold Holds
        rw [x10, mem_still]; exact id
      write := fun r => by
        obtain ⟨same, w⟩ := d.write r
        unfold SameOutside at same ⊢
        rw [s_mc, mem_still] at same
        refine ⟨same, fun c hc => ?_⟩
        obtain ⟨dk, ok⟩ := w c hc
        exact ⟨dk, x10 ▸ ok⟩
      rest := d.rest }⟩

theorem put_all {p : Places} {I : Image} (of : Of p I) (a b : Dump) (h : All (putLines p a b)) :
    atM (stateOf a) I.putn ∧ PutDoes2 (mc a) (mc b) := by
  obtain ⟨at_, d⟩ := put_is of a b h
  have m := d.mem
  rw [s_mc, mem_still] at m
  exact ⟨at_, { ret := returns2 _ a b d.ret, mem := m, out := d.out, rest := d.rest }⟩

#print axioms init_all
#print axioms io_all
#print axioms put_all

end Real
