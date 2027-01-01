/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The lines of `Lines.lean` ARE the driver contracts of Restricted/Kernel.lean: for the states
made from two dumps, if every line holds, the contract holds between them, with the clock of the
second state set back to that of the first (`still`). The clock line is false on every real run:
`mcycle` and `mtime` move during a driver call, and the contracts say that they do not. -/
import Restricted.Kernel
import Lines

set_option maxRecDepth 100000

namespace Real
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc)


/-! ## a state of the model from a dump -/

def memOf (r : ByteArray) : Std.ExtHashMap Nat (BitVec 8) :=
  (List.range r.size).foldl (fun m i => m.insert (base + i) (r[i]!).toBitVec) ∅

def val (d : Dump) (n : String) : BitVec 64 := ((d.named n).getD 0).toBitVec

/-- the registers that are not x registers, as far as the dump has them -/
def csrs (d : Dump) : Proven.Regs :=
  (∅ : Proven.Regs)
    |>.insert .cur_privilege (if d.named "priv" = some 3 then .Machine else .User)
    |>.insert .mstatus (val d "mstatus") |>.insert .mie (val d "mie") |>.insert .mip (val d "mip")
    |>.insert .mtvec (val d "mtvec") |>.insert .mepc (val d "mepc") |>.insert .mcause (val d "mcause")
    |>.insert .mtval (val d "mtval") |>.insert .mscratch (val d "mscratch")
    |>.insert .medeleg (val d "medeleg") |>.insert .mideleg (val d "mideleg")
    |>.insert .satp (val d "satp") |>.insert .mcycle (val d "mcycle") |>.insert .mtime (val d "time")

def xs (d : Dump) (m : Proven.Regs) : Proven.Regs :=
  (List.finRange 32).foldl (fun m j => Proven.xset m j (d.reg j.val).toBitVec)
    (m.insert .PC d.pc.toBitVec)

def stateOf (d : Dump) : St :=
  { regs := xs d (csrs d), choiceState := (), mem := memOf d.ram, tags := (), cycleCount := 0,
    sailOutput := #[] }

def blockAt' (disk : ByteArray) (n : Nat) : Block := Vector.ofFn fun i => ⟨(disk[512 * n + i.val]!).toBitVec⟩
def diskOf (disk : ByteArray) : Disk := fun n => blockAt' disk n.toNat
def bytesOf (b : ByteArray) : List UInt8 := b.data.toList

def mc (d : Dump) : Mc := ⟨stateOf d, diskOf d.disk, bytesOf d.out, 1⟩

/-- `b` with the clock registers of `a` -/
def still (a b : Dump) : Dump := { b with csr := a.csr.filter (fun p => clocks.contains p.1) ++ b.csr }

/-! ## what is in such a state -/

theorem mem_memOf (r : ByteArray) (a : Nat) :
    (memOf r)[a]? = if base ≤ a ∧ a < base + r.size then some (r[a - base]!).toBitVec else none := by
  have : ∀ n, ((List.range n).foldl (fun m i => m.insert (base + i) (r[i]!).toBitVec)
      (∅ : Std.ExtHashMap Nat (BitVec 8)))[a]? =
      if base ≤ a ∧ a < base + n then some (r[a - base]!).toBitVec else none := by
    intro n
    induction n with
    | zero =>
      rw [List.range_zero, List.foldl_nil, Std.ExtHashMap.getElem?_empty, if_neg (by omega)]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Std.ExtHashMap.getElem?_insert, ih]
      by_cases h : base + n = a
      · rw [if_pos (by simpa using h), if_pos (by omega), show a - base = n by omega]
      · rw [if_neg (by simpa using h)]
        by_cases h' : base ≤ a ∧ a < base + n
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
  exact this r.size

theorem xval_fold (v : Fin 32 → BitVec 64) (j : Fin 32) (h : j ≠ 0) :
    ∀ (l : List (Fin 32)) (m : Proven.Regs), Proven.xval (l.foldl (fun m i => Proven.xset m i (v i)) m) j =
      if j ∈ l then v j else Proven.xval m j
  | [], _ => by simp
  | i :: l, m => by
    rw [List.foldl_cons, xval_fold v j h l, Proven.xval_xset]
    by_cases hl : j ∈ l
    · simp [hl]
    by_cases e : j = i
    · subst e; simp [hl, h]
    · simp [hl, e]

theorem xset_other (m : Proven.Regs) (i : Fin 32) (v : BitVec 64) (r : Register)
    (hr : r ∉ Proven.xregs) : (Proven.xset m i v).get? r = m.get? r := by
  have ne : ∀ q ∈ Proven.xregs, q ≠ r := fun q hq e => hr (e ▸ hq)
  unfold Proven.xset
  split <;> first
    | rfl
    | (rw [Std.ExtDHashMap.get?_insert, dif_neg]; simpa using ne _ (by decide))

theorem get_fold (v : Fin 32 → BitVec 64) (r : Register) (hr : r ∉ Proven.xregs) :
    ∀ (l : List (Fin 32)) (m : Proven.Regs),
      (l.foldl (fun m i => Proven.xset m i (v i)) m).get? r = m.get? r
  | [], _ => rfl
  | i :: l, m => by rw [List.foldl_cons, get_fold v r hr l, xset_other _ _ _ _ hr]

theorem contains_xset (a b : Proven.Regs) (i : Fin 32) (v w : BitVec 64) (r : Register)
    (h : a.contains r = true → b.contains r = true) :
    (Proven.xset a i v).contains r = true → (Proven.xset b i w).contains r = true := by
  unfold Proven.xset
  split <;> first
    | exact h
    | (simp only [Std.ExtDHashMap.contains_insert, Bool.or_eq_true]; exact Or.imp_right h)

theorem contains_fold (v w : Fin 32 → BitVec 64) (r : Register) :
    ∀ (l : List (Fin 32)) (a b : Proven.Regs), (a.contains r = true → b.contains r = true) →
      (l.foldl (fun m i => Proven.xset m i (v i)) a).contains r = true →
      (l.foldl (fun m i => Proven.xset m i (w i)) b).contains r = true
  | [], _, _, h => h
  | i :: l, _, _, h => contains_fold v w r l _ _ (contains_xset _ _ _ _ _ _ h)

theorem get_x (d : Dump) (j : Fin 32) (h : j ≠ 0) : Kernel.reg (stateOf d) j = (d.reg j.val).toBitVec := by
  show Proven.xval (xs d (csrs d)) j = _
  rw [xs, xval_fold (fun i => (d.reg i.val).toBitVec) j h, if_pos (List.mem_finRange j)]

theorem get_x0 (a b : Dump) : Kernel.reg (stateOf a) 0 = Kernel.reg (stateOf b) 0 := by
  simp only [Kernel.reg, Proven.xval]

theorem get_pc (d : Dump) : pc (stateOf d) = some d.pc.toBitVec := by
  show (xs d (csrs d)).get? .PC = _
  rw [xs, get_fold _ _ (by decide), Std.ExtDHashMap.get?_insert_self]

theorem get_other (d : Dump) (r : Register) (hx : r ∉ Proven.xregs) (hp : r ≠ .PC) :
    (stateOf d).regs.get? r = (csrs d).get? r := by
  show (xs d (csrs d)).get? r = _
  rw [xs, get_fold _ _ hx, Std.ExtDHashMap.get?_insert, dif_neg (by simpa using Ne.symm hp)]

/-- the registers of `csrs` are there whatever the values -/
theorem there_csrs (a b : Dump) (r : Register) (h : (csrs a).contains r = true) :
    (csrs b).contains r = true := by
  simp only [csrs, Std.ExtDHashMap.contains_insert] at h ⊢
  exact h

theorem there_of (a b : Dump) (r : Register) (h : (stateOf a).regs.contains r = true) :
    (stateOf b).regs.contains r = true := by
  refine contains_fold _ _ r (List.finRange 32) _ _ (fun h => ?_) h
  simp only [Std.ExtDHashMap.contains_insert, Bool.or_eq_true] at h ⊢
  exact h.imp_right (there_csrs a b r)

/-! ## what the lines say -/

def All (l : List (String × Bool)) : Prop := ∀ p ∈ l, p.2 = true

theorem lookup_kept (n : String) (hc : clocks.contains n = false) (hk : counters.contains n = false) :
    ∀ a b : List (String × UInt64), a.map (·.1) = b.map (·.1) →
    (a.zip b).all (fun (p, q) => clocks.contains p.1 || counters.contains p.1 || p.2 == q.2) = true →
    a.lookup n = b.lookup n
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | (k, v) :: a, (k', v') :: b, h, e => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, ht⟩ := h
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at e
    have ih := lookup_kept n hc hk a b ht e.2
    simp only [List.lookup_cons]
    split
    · next h =>
      obtain rfl : n = k := by simpa using h
      have := e.1
      rw [hc, hk] at this
      simpa using this
    · exact ih

theorem lookup_filter (q : String → Bool) (n : String) : ∀ l : List (String × UInt64),
    (l.filter fun p => q p.1).lookup n = if q n then l.lookup n else none
  | [] => by simp
  | (k, v) :: l => by
    have ih := lookup_filter q n l
    by_cases e : n = k
    · subst e
      by_cases h : q n = true
      · simp [h]
      · rw [List.filter_cons_of_neg (by exact h), ih, if_neg h, if_neg h]
    · have nb : (n == k) = false := by simpa using e
      by_cases h : q k = true
      · rw [List.filter_cons_of_pos (by exact h), List.lookup_cons, List.lookup_cons, nb]
        exact ih
      · rw [List.filter_cons_of_neg (by exact h), List.lookup_cons, nb]
        exact ih

theorem names_still (a b : Dump) (h : a.csr.map (·.1) = b.csr.map (·.1))
    (e : (a.csr.zip b.csr).all (fun (p, q) => clocks.contains p.1 || counters.contains p.1 || p.2 == q.2) = true)
    (n : String) (hk : counters.contains n = false) : (still a b).named n = a.named n := by
  have f : (still a b).named n =
      if clocks.contains n then (a.csr.lookup n).or (b.csr.lookup n) else b.csr.lookup n := by
    unfold still Dump.named
    simp only [List.lookup_append, lookup_filter (fun k => clocks.contains k)]
    split
    · rfl
    · rfl
  unfold Dump.named at f ⊢
  rw [f]
  split
  · next hc =>
    cases ha : a.csr.lookup n with
    | some v => rfl
    | none =>
      rw [Option.none_or]
      rw [List.lookup_eq_none_iff] at ha ⊢
      intro p hp
      have : p.1 ∈ b.csr.map (·.1) := List.mem_map_of_mem hp
      rw [← h] at this
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      rw [← e]; exact ha q hq
  · next hc => exact (lookup_kept n (by simpa using hc) hk _ _ h e).symm

theorem csrs_still (a b : Dump) (h : keptCsr a b = true) : csrs (still a b) = csrs a := by
  simp only [keptCsr, Bool.and_eq_true, beq_iff_eq] at h
  have e := fun n hk => names_still a b h.1 h.2 n hk
  unfold csrs val
  rw [e "priv" (by decide), e "mstatus" (by decide), e "mie" (by decide), e "mip" (by decide),
    e "mtvec" (by decide), e "mepc" (by decide), e "mcause" (by decide), e "mtval" (by decide),
    e "mscratch" (by decide), e "medeleg" (by decide), e "mideleg" (by decide), e "satp" (by decide),
    e "mcycle" (by decide), e "time" (by decide)]

theorem still_reg (a b : Dump) (j : Fin 32) : Kernel.reg (stateOf (still a b)) j = Kernel.reg (stateOf b) j := by
  by_cases h : j = 0
  · subst h; exact get_x0 _ _
  · rw [get_x _ _ h, get_x _ _ h]; rfl

theorem kept_reg (a b : Dump) (l : List Nat) (h : keptX a b l = true) (j : Fin 32) (hj : j.val ∈ l) :
    Kernel.reg (stateOf (still a b)) j = Kernel.reg (stateOf a) j := by
  rw [still_reg]
  by_cases h0 : j = 0
  · subst h0; exact get_x0 _ _
  have := List.all_eq_true.1 h _ hj
  rw [get_x _ _ h0, get_x _ _ h0, show b.reg j.val = a.reg j.val by simpa using this]

theorem back_pc (a b : Dump) (h : (b.pc == a.reg 1) = true) :
    pc (stateOf (still a b)) = some (Kernel.reg (stateOf a) 1) := by
  rw [get_pc, get_x _ _ (by decide)]
  show some b.pc.toBitVec = some (a.reg 1).toBitVec
  rw [show b.pc = a.reg 1 by simpa using h]

theorem csr_same (a b : Dump) (h : keptCsr a b = true) (r : Register) (hx : r ∉ Proven.xregs)
    (hp : r ≠ .PC) : (stateOf (still a b)).regs.get? r = (stateOf a).regs.get? r := by
  rw [get_other _ _ hx hp, get_other _ _ hx hp, csrs_still a b h]

theorem same_get (a b : ByteArray) (i j k : Nat) (h : same a b i j = true) (h1 : i ≤ k) (h2 : k < j)
    (hs : a.size = b.size) (hk : k < a.size) : a[k]! = b[k]! := by
  have e : a.extract i j = b.extract i j := of_decide_eq_true h
  have d := congrArg (fun x => x.data[k - i]?) e
  simp only [ByteArray.data_extract, Array.getElem?_extract] at d
  have hb : k < b.size := hs ▸ hk
  have sa : a.data.size = a.size := rfl
  have sb : b.data.size = b.size := rfl
  rw [if_pos (by omega), if_pos (by omega), show i + (k - i) = k by omega] at d
  rw [getElem!_pos a k hk, getElem!_pos b k hb]
  rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)] at d
  exact Option.some.inj d

/-- the line `outside` is `SameOutside` -/
theorem outside_same (a b d : Dump) (lo hi lo' hi' : Nat) (h : outside a b lo hi lo' hi' = true)
    (hd : d.ram = b.ram) :
    SameOutside (stateOf a) (stateOf d) [(lo, hi), (lo', hi')] ∧ a.ram.size = b.ram.size := by
  simp only [outside, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, s1⟩, s2⟩, s3⟩ := h
  refine ⟨fun addr ha => ?_, hs⟩
  have o := ha (lo, hi) (.head _)
  have o' := ha (lo', hi') (.tail _ (.head _))
  simp only at o o'
  show (memOf d.ram)[addr]? = (memOf a.ram)[addr]?
  rw [mem_memOf, mem_memOf, hd, ← hs]
  split
  · next r =>
    have : a.ram[addr - base]! = b.ram[addr - base]! := by
      by_cases c1 : addr < lo
      · exact same_get _ _ _ _ _ s1 (by omega) (by omega) hs (by omega)
      by_cases c2 : addr < lo'
      · exact same_get _ _ _ _ _ s2 (by omega) (by omega) hs (by omega)
      · exact same_get _ _ _ _ _ s3 (by omega) (by omega) hs (by omega)
    rw [this]
  · rfl

theorem bytes_there (a d : Dump) (h : a.ram.size = d.ram.size) (addr : Nat)
    (p : ((stateOf a).mem[addr]?).isSome = true) : ((stateOf d).mem[addr]?).isSome = true := by
  change ((memOf a.ram)[addr]?).isSome = true at p
  show ((memOf d.ram)[addr]?).isSome = true
  rw [mem_memOf] at p ⊢
  rw [← h]
  split at p
  · next c => rw [if_pos c]; rfl
  · cases p

/-! ## the three contracts -/

/-- the places that the lines use are those of the image -/
structure Of (p : Places) (I : Image) : Prop where
  blkInit : p.blkInit = I.blkInit.toNat
  blkIo : p.blkIo = I.blkIo.toNat
  putn : p.putn = I.putn.toNat
  queue : p.queue = I.queue.toNat
  queueEnd : p.queueEnd = I.queueEnd.toNat
  blockbuf : p.blockbuf = I.blockbuf.toNat

theorem atM_of (a : Dump) (w : BitVec 64) (h : (a.pc.toNat == w.toNat && a.named "priv" == some 3) = true) :
    atM (stateOf a) w := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨?_, ?_⟩
  · rw [get_pc]; exact congrArg some (BitVec.eq_of_toNat_eq h.1)
  · rw [get_other _ _ (by decide) (by decide)]
    simp [csrs, Std.ExtDHashMap.get?_insert, h.2]

theorem init_is {p : Places} {I : Image} (of : Of p I) (a b : Dump) (blocks : UInt64)
    (size : blocks.toNat = a.disk.size / 512) (h : All (initLines p a b)) :
    atM (stateOf a) I.blkInit ∧ InitDoes I blocks (mc a) (mc (still a b)) := by
  simp only [All, initLines, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at h
  obtain ⟨at_, saved, back, csr, bl, mem, dk, out⟩ := h
  rw [of.blkInit] at at_
  rw [of.queue, of.queueEnd] at mem
  obtain ⟨same, sizes⟩ := outside_same a b (still a b) _ _ _ _ mem rfl
  refine ⟨atM_of a _ at_, ?_⟩
  refine
    { ret := fun j hj => kept_reg a b _ saved j (by revert hj; revert j; decide)
      back := back_pc a b back
      csr := fun r hx hp _ _ _ => csr_same a b csr r hx hp
      there := fun r hr => there_of a _ r hr
      bytes := fun addr hp => bytes_there a _ sizes addr hp
      blocks := by
        show (Kernel.reg (stateOf (still a b)) 27).toNat = _
        rw [still_reg, get_x _ _ (by decide), size]
        show (b.reg 27).toNat = _
        simpa using bl
      mem := fun addr ha => same addr fun r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ha _ (.head _)
        · rcases List.mem_singleton.1 hr with rfl
          have := ha _ (.head _)
          simp only at this ⊢
          omega
      rest := ⟨?_, ?_, rfl⟩ }
  · show diskOf b.disk = diskOf a.disk
    rw [show a.disk = b.disk from of_decide_eq_true dk]
  · show bytesOf b.out = bytesOf a.out
    rw [show a.out = b.out from of_decide_eq_true out]

theorem ret_is (a b : Dump) (h : All (retLines a b)) (sizes : a.ram.size = b.ram.size) :
    Returns (stateOf a) (stateOf (still a b)) := by
  simp only [All, retLines, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at h
  obtain ⟨back, saved, csr⟩ := h
  exact
    { back := back_pc a b back
      saved := fun j hj => kept_reg a b _ saved j (by revert hj; revert j; decide)
      csr := fun r hx hp _ _ _ => csr_same a b csr r hx hp
      there := fun r hr => there_of a _ r hr
      bytes := fun addr hp => bytes_there a (still a b) sizes addr hp }

theorem put_is {p : Places} {I : Image} (of : Of p I) (a b : Dump) (h : All (putLines p a b)) :
    atM (stateOf a) I.putn ∧ PutDoes (mc a) (mc (still a b)) := by
  simp only [All, putLines, retLines, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨at_, back, saved, csr, mem, inside, out, dk⟩ := h
  rw [of.putn] at at_
  have ram : a.ram = b.ram := of_decide_eq_true mem
  refine ⟨atM_of a _ at_, ?_⟩
  have R := ret_is a b (by
    simp only [All, retLines, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]; exact ⟨back, saved, csr⟩) (by rw [ram])
  simp only [Bool.and_eq_true, decide_eq_true_eq] at inside
  have x10 : (Kernel.reg (stateOf a) 10).toNat = (a.reg 10).toNat := by rw [get_x _ _ (by decide)]; rfl
  have x11 : (Kernel.reg (stateOf a) 11).toNat = (a.reg 11).toNat := by rw [get_x _ _ (by decide)]; rfl
  let l := bytesOf (a.ram.extract ((a.reg 10).toNat - base) ((a.reg 10).toNat - base + (a.reg 11).toNat))
  have sa : a.ram.data.size = a.ram.size := rfl
  have len : l.length = (a.reg 11).toNat := by
    simp only [l, bytesOf, ByteArray.data_extract, Array.length_toList, Array.size_extract]
    omega
  refine
    { ret := R
      mem := by show memOf b.ram = memOf a.ram; rw [ram]
      out := ⟨l, by show l.length = (Kernel.reg (stateOf a) 11).toNat; rw [x11, len], ?_, ?_⟩
      rest := ⟨by show diskOf b.disk = diskOf a.disk; rw [show a.disk = b.disk from of_decide_eq_true dk], rfl⟩ }
  · intro i hi
    show (memOf a.ram)[(Kernel.reg (stateOf a) 10).toNat + i]? = some (l[i]).toBitVec
    rw [len] at hi
    rw [x10, mem_memOf, if_pos (by omega),
      show (a.reg 10).toNat + i - base = (a.reg 10).toNat - base + i by omega]
    rw [getElem!_pos a.ram _ (by omega)]
    simp only [l, bytesOf, ByteArray.data_extract, Array.getElem_toList, Array.getElem_extract]
    rfl
  · have e : b.out = a.out ++ a.ram.extract ((a.reg 10).toNat - base)
        ((a.reg 10).toNat - base + (a.reg 11).toNat) := of_decide_eq_true out
    show bytesOf b.out = bytesOf a.out ++ l
    rw [e]; simp [bytesOf, l]

theorem holds_block (a : Dump) (at_ : Nat) (hlo : base ≤ at_) (hhi : at_ + 512 ≤ base + a.ram.size)
    (c : Block) (h : Holds (stateOf a) at_ c.toList) :
    ∀ i (hi : i < 512), c[i] = a.ram[at_ - base + i]! := by
  intro i hi
  have := h i (by simpa using hi)
  change (memOf a.ram)[at_ + i]? = _ at this
  rw [mem_memOf, if_pos (by omega), show at_ + i - base = at_ - base + i by omega] at this
  have e := Option.some.inj this
  apply UInt8.toBitVec_inj.1
  rw [e]; simp

attribute [local irreducible] base in
/-- 512 bytes of memory at `at_`, read in the model and on the dump -/
theorem get_block (r : ByteArray) (at_ i : Nat) (lo : base ≤ at_) (h : at_ + 512 ≤ base + r.size)
    (hi : i < 512) : (memOf r)[at_ + i]? = some (r[at_ - base + i]!).toBitVec ∧
      (r.extract (at_ - base) (at_ - base + 512))[i]! = r[at_ - base + i]! := by
  have sr : r.data.size = r.size := rfl
  have inside : at_ - base + 512 ≤ r.size := by omega
  have e : at_ + i - base = at_ - base + i := by omega
  refine ⟨?_, ?_⟩
  · rw [mem_memOf, if_pos ⟨by omega, by omega⟩, e]
  · have len : i < (r.extract (at_ - base) (at_ - base + 512)).size := by
      rw [ByteArray.size_extract, Nat.min_eq_left inside, Nat.add_sub_cancel_left]; exact hi
    rw [getElem!_pos _ i len, getElem!_pos r _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) inside),
      ByteArray.getElem_extract]

/-- a driver and disk that does what this call did -/
def seen (ok : Bool) (after : Disk) : Driver where
  read _ d n := if ok then some (d n) else none
  write _ d n x :=
    (fun m => if m = n then (if ok then x else after n) else d m, ok)

theorem seen_good (ok : Bool) (after : Disk) : (seen ok after).Good where
  read_true t d n x h := by
    simp only [seen] at h; split at h
    · exact (Option.some.inj h).symm
    · cases h
  read_fails_alike t d d' n h := by
    simp only [seen] at h ⊢; cases ok <;> simp_all
  write_only t d n x c h := by simp [seen, h]
  write_fails_alike _ _ _ _ _ := rfl
  write_alike t d d' n x _ := by simp [seen]
  write_done t d n x h := by
    simp only [seen] at h ⊢
    simp [h]

theorem block_eq (disk : ByteArray) (n : Nat) (x : ByteArray) (h : blockOf disk n = x)
    (hs : 512 * n + 512 ≤ disk.size) (i : Nat) (hi : i < 512) : disk[512 * n + i]! = x[i]! := by
  have sd : disk.data.size = disk.size := rfl
  have xs : x.size = 512 := by
    rw [← h]; simp only [blockOf, ByteArray.size_extract]; omega
  rw [getElem!_pos disk _ (by omega), getElem!_pos x i (by omega)]
  subst h
  simp [blockOf, ByteArray.getElem_extract]

theorem io_is {p : Places} {I : Image} (of : Of p I) (a b : Dump) (blocks : UInt64)
    (size : blocks.toNat = a.disk.size / 512) (h : All (ioLines p a b)) :
    atM (stateOf a) I.blkIo ∧ Asked blocks (mc a) ∧
      ∃ v : Driver, v.Good ∧ IoGives I v (mc a) (mc (still a b)) := by
  unfold ioLines askedLine retLines at h
  simp only [All, List.mem_append, or_imp, forall_and, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at h
  obtain ⟨⟨⟨⟨at_, asked⟩, back, saved, csr⟩, kind⟩, out⟩ := h
  rw [of.blkIo] at at_
  have x10 : Kernel.reg (stateOf a) 10 = (a.reg 10).toBitVec := get_x a 10 (by decide)
  have x11 : (Kernel.reg (stateOf a) 11).toNat = (a.reg 11).toNat := by rw [get_x _ _ (by decide)]; rfl
  have y10 : Kernel.reg (stateOf (still a b)) 10 = (b.reg 10).toBitVec := by
    rw [still_reg]; exact get_x b 10 (by decide)
  have isz : ∀ w : UInt64, w.toBitVec = 0 ↔ w = 0 := fun w =>
    ⟨fun e => UInt64.toBitVec_inj.1 e, fun e => by rw [e]; rfl⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at asked
  have small : (a.reg 11).toNat < 2 ^ 64 := (a.reg 11).toNat_lt
  have nb : (Kernel.reg (stateOf a) 11).toNat.toUInt64 = a.reg 11 := by rw [x11]; simp
  have Ask : Asked blocks (mc a) := by
    refine ⟨?_, ?_⟩
    · show Kernel.reg (stateOf a) 10 = 0 ∨ Kernel.reg (stateOf a) 10 = 1
      rw [x10]
      rcases asked.1 with e | e <;> rw [e]
      · exact .inl rfl
      · exact .inr rfl
    · show (Kernel.reg (stateOf a) 11).toNat < blocks.toNat
      rw [x11, size]; exact asked.2
  refine ⟨atM_of a _ at_, Ask, seen (b.reg 10 == 0) (diskOf b.disk), seen_good _ _, ?_⟩
  have outs : bytesOf b.out = bytesOf a.out := by rw [show a.out = b.out from of_decide_eq_true out]
  have R : a.ram.size = b.ram.size → Returns (stateOf a) (stateOf (still a b)) := fun s =>
    ret_is a b (by
      simp only [All, retLines, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]; exact ⟨back, saved, csr⟩) s
  by_cases rd : a.reg 10 = 0
  · rw [if_pos (by simpa using rd)] at kind
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kind
    obtain ⟨dk, mem, got⟩ := kind
    rw [of.blockbuf, of.queue, of.queueEnd] at mem
    obtain ⟨same, sizes⟩ := outside_same a b (still a b) _ _ _ _ mem rfl
    have disk : diskOf b.disk = diskOf a.disk := by rw [show a.disk = b.disk from of_decide_eq_true dk]
    refine
      { ret := R sizes
        read := fun _ => ⟨disk, fun addr ha => same addr fun r hr => ?_, ?_⟩
        write := fun w => absurd (show Kernel.reg (mc a).s 10 = 0 by show Kernel.reg (stateOf a) 10 = 0; rw [x10, rd]; rfl) w
        rest := ⟨outs, rfl⟩ }
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact ha _ (.tail _ (.head _))
      · rcases List.mem_singleton.1 hr with rfl
        exact ha _ (.head _)
    · show match (seen (b.reg 10 == 0) (diskOf b.disk)).read 0 (diskOf a.disk)
          (Kernel.reg (stateOf a) 11).toNat.toUInt64 with
        | some c => Kernel.reg (stateOf (still a b)) 10 = 0 ∧ Holds (stateOf (still a b)) I.blockbuf.toNat c.toList
        | none => Kernel.reg (stateOf (still a b)) 10 ≠ 0
      rw [nb]
      by_cases ok : b.reg 10 = 0
      · simp only [seen, ok, BEq.rfl, if_true]
        refine ⟨by rw [y10, ok]; rfl, fun i hi => ?_⟩
        have hi' : i < 512 := by simpa using hi
        rw [ok] at got
        simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at got
        obtain ⟨eq, whole⟩ := got
        rw [of.blockbuf] at eq
        have wh : 512 * (a.reg 11).toNat + 512 ≤ a.disk.size := by
          simp only [blockOf, ByteArray.size_extract] at whole; omega
        have len : (b.ram.extract (I.blockbuf.toNat - base) (I.blockbuf.toNat - base + 512)).size = 512 := by
          rw [eq]; exact whole
        rw [ByteArray.size_extract] at len
        have lo : base ≤ I.blockbuf.toNat := by
          rw [← of.blockbuf]
          simp only [outside, Bool.and_eq_true, decide_eq_true_eq] at mem
          rw [of.blockbuf]; exact mem.1.1.1.1.1.1.1.2
        show (memOf b.ram)[I.blockbuf.toNat + i]? = _
        have hb : I.blockbuf.toNat + 512 ≤ base + b.ram.size := by
          simp only [outside, Bool.and_eq_true, decide_eq_true_eq] at mem
          exact Nat.le_trans mem.1.1.1.1.1.2 (Nat.le_trans mem.1.1.1.1.2 (sizes ▸ mem.1.1.1.2))
        obtain ⟨M, B⟩ := get_block b.ram _ i lo hb hi'
        rw [M]
        have A := block_eq a.disk _ _ eq.symm wh i hi'
        rw [← B, ← A]
        simp [diskOf, blockAt', Vector.getElem_toList]
      · have f : (b.reg 10 == 0) = false := by simpa using ok
        simp only [seen, f, Bool.false_eq_true, if_false]
        rw [y10]
        exact fun e => ok ((isz _).1 e)
  · have rd' : (a.reg 10 == 0) = false := by simpa using rd
    rw [rd', if_neg (by decide)] at kind
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at kind
    obtain ⟨mem, others, done, whole⟩ := kind
    rw [of.queue, of.queueEnd] at mem
    rw [of.blockbuf] at done whole
    obtain ⟨same, sizes⟩ := outside_same a b (still a b) _ _ _ _ mem rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at whole
    obtain ⟨⟨whole, hhi⟩, hlo⟩ := whole
    simp only [Bool.and_eq_true, beq_iff_eq] at others
    obtain ⟨⟨dsz, before⟩, after_⟩ := others
    refine
      { ret := R sizes
        read := fun w => absurd (show Kernel.reg (stateOf a) 10 = 0 from w) (by rw [x10]; exact fun e => rd ((isz _).1 e))
        write := fun _ => ⟨fun addr ha => same addr fun r hr => ?_, fun c hc => ?_⟩
        rest := ⟨outs, rfl⟩ }
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact ha _ (.head _)
      · rcases List.mem_singleton.1 hr with rfl
        have := ha _ (.head _)
        simp only at this ⊢
        omega
    · show diskOf b.disk = ((seen (b.reg 10 == 0) (diskOf b.disk)).write 0 (diskOf a.disk)
            (Kernel.reg (stateOf a) 11).toNat.toUInt64 c).1 ∧
          (Kernel.reg (stateOf (still a b)) 10 = 0 ↔ ((seen (b.reg 10 == 0) (diskOf b.disk)).write 0 (diskOf a.disk)
            (Kernel.reg (stateOf a) 11).toNat.toUInt64 c).2 = true)
      rw [nb, y10]
      refine ⟨?_, by simp only [seen, beq_iff_eq]; exact isz _⟩
      funext m
      show diskOf b.disk m = if m = a.reg 11 then (if b.reg 10 == 0 then c else diskOf b.disk (a.reg 11))
        else diskOf a.disk m
      by_cases em : m = a.reg 11
      · subst em
        rw [if_pos rfl]
        by_cases ok : b.reg 10 = 0
        · rw [if_pos (by simpa using ok)]
          rw [ok] at done
          simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at done
          have cc := holds_block a I.blockbuf.toNat hlo hhi c hc
          apply Vector.ext
          intro i hi
          rw [cc i hi]
          have A := block_eq b.disk _ _ done (by omega) i hi
          have B := (get_block a.ram _ i hlo hhi hi).2
          rw [← B, ← A]
          simp [diskOf, blockAt']
        · rw [if_neg (by simpa using ok)]
      · rw [if_neg em]
        apply Vector.ext
        intro i hi
        simp only [diskOf, blockAt', Vector.getElem_ofFn]
        have ne : m.toNat ≠ (a.reg 11).toNat := fun e => em (UInt64.toNat_inj.1 e)
        have : b.disk[512 * m.toNat + i]! = a.disk[512 * m.toNat + i]! := by
          by_cases inb : 512 * m.toNat + i < a.disk.size
          · by_cases lt : m.toNat < (a.reg 11).toNat
            · exact (same_get _ _ _ _ _ before (by omega) (by omega) dsz inb).symm
            · exact (same_get _ _ _ _ _ after_ (by omega) inb dsz inb).symm
          · rw [getElem!_neg a.disk _ inb, getElem!_neg b.disk _ (by rw [← dsz]; exact inb)]
        rw [this]

end Real

#print axioms Real.init_is
#print axioms Real.io_is
#print axioms Real.put_is
