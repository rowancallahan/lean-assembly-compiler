/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- `Boot` (Restricted/Kernel.lean) on a dump of the real machine at the system's first instruction:
its clauses as lines, and a proof that the lines give `Boot`. Registers that QEMU's stub does not
show are given the demanded values in the model state: NOT observed. -/
import Claim
import Restricted.KernelBoot
import Restricted.KernelStep

namespace Real
open LeanRV64D LeanRV64D.Functions Sail Box Restricted Restricted.Kernel
open Restricted.Kernel (pc)

set_option maxRecDepth 1000000

def eq64 (d : Dump) (n : String) (v : BitVec 64) : Bool := decide ((d.named n).map (·.toBitVec) = some v)

def text : ByteArray := ⟨(textBytes.map UInt8.ofBitVec).toArray⟩
def input : ByteArray := ⟨(inputBytes.map UInt8.ofBitVec).toArray⟩

/-- `b` is in `r` from `at_` on. (A function of `at_`: the kernel must not add a literal to the size
of `b`, which makes it compute `b`.) -/
def isAt (r : ByteArray) (at_ : Nat) (b : ByteArray) : Bool := decide (r.extract at_ (at_ + b.size) = b)

def present : List String := ["mscratch", "mtvec", "medeleg", "mideleg", "satp", "senvcfg", "mepc",
  "mcause", "mtval", "mip", "mie", "minstret", "mcounteren", "time"]

def bootLines (d : Dump) : List (String × Bool) :=
  [ ("machine.priv: Machine mode", eq64 d "priv" 3),
    ("machine.misa: there, C M S U, 64-bit", (d.named "misa").isSome &&
      (_get_Misa_C (val d "misa") == 1#1 && _get_Misa_M (val d "misa") == 1#1 &&
       _get_Misa_S (val d "misa") == 1#1 && _get_Misa_U (val d "misa") == 1#1 &&
       _get_Misa_MXL (val d "misa") == 2#2)),
    ("machine.mstatus there", (d.named "mstatus").isSome),
    ("machine.mstatus.MIE = 0", _get_Mstatus_MIE (val d "mstatus") == 0#1),
    ("machine.mstatus.MPRV = 0", _get_Mstatus_MPRV (val d "mstatus") == 0#1),
    ("machine.mstatus.SXL = 2", _get_Mstatus_SXL (val d "mstatus") == 2#2),
    ("machine.mstatus.MPP /= 2", _get_Mstatus_MPP (val d "mstatus" &&& 18446744073709551607#64) != 2#2),
    ("machine.mstatus kept bits as after reset", val d "mstatus" &&& keptMask == 0x0000000A00000000#64),
    ("machine.mcountinhibit = 0", eq64 d "mcountinhibit" 0),
    ("machine.menvcfg: there, no unnamed bit",
      (d.named "menvcfg").isSome && val d "menvcfg" &&& menvWpri == 0#64),
    ("machine.pmpcfg0 = 0", eq64 d "pmpcfg0" 0),
    ("machine.pmpcfg2 = 0", eq64 d "pmpcfg2" 0),
    ("machine: the other CSRs of Rep are there", present.all fun n => (d.named n).isSome),
    ("hart0: mhartid = 0", eq64 d "mhartid" 0),
    ("at_start: pc = 0x80000000", d.pc.toBitVec == at_start),
    ("ram: 32 MiB from 0x80000000", d.ram.size == 0x2000000),
    ("code: the words of KernelImage.lean", isAt d.ram 0 text),
    ("input: at inbuf", isAt d.ram 0x100000 input),
    ("fresh: nothing on the serial line", decide (d.out.size = 0)) ]

/-! ## the model state -/

attribute [local irreducible] textBytes inputBytes text input isAt

def cfgOf (d : Dump) : Vector (BitVec 8) 64 := Vector.ofFn fun i =>
  if i.val < 8 then (val d "pmpcfg0").extractLsb' (8 * i.val) 8
  else if i.val < 16 then (val d "pmpcfg2").extractLsb' (8 * (i.val - 8)) 8
  else 0#8

def paOf (d : Dump) : Vector (BitVec 64) 64 := Vector.ofFn fun i => val d s!"pmpaddr{i.val}"

/-- every x register is there; `xs` then gives it the dumped value -/
def noX : Proven.Regs := (∅ : Proven.Regs) |>.insert .x1 0#64 |>.insert .x2 0#64 |>.insert .x3 0#64 |>.insert .x4 0#64 |>.insert .x5 0#64 |>.insert .x6 0#64 |>.insert .x7 0#64 |>.insert .x8 0#64 |>.insert .x9 0#64 |>.insert .x10 0#64 |>.insert .x11 0#64 |>.insert .x12 0#64 |>.insert .x13 0#64 |>.insert .x14 0#64 |>.insert .x15 0#64 |>.insert .x16 0#64 |>.insert .x17 0#64 |>.insert .x18 0#64 |>.insert .x19 0#64 |>.insert .x20 0#64 |>.insert .x21 0#64 |>.insert .x22 0#64 |>.insert .x23 0#64 |>.insert .x24 0#64 |>.insert .x25 0#64 |>.insert .x26 0#64 |>.insert .x27 0#64 |>.insert .x28 0#64 |>.insert .x29 0#64 |>.insert .x30 0#64 |>.insert .x31 0#64

def bootCsrs (d : Dump) : Proven.Regs :=
  noX
    |>.insert .cur_privilege (if d.named "priv" = some 3 then .Machine else .User)
    |>.insert .misa (val d "misa") |>.insert .mstatus (val d "mstatus")
    |>.insert .mcountinhibit ((val d "mcountinhibit").setWidth 32)
    |>.insert .minstret (val d "minstret") |>.insert .mideleg (val d "mideleg")
    |>.insert .mip (val d "mip") |>.insert .mie (val d "mie") |>.insert .menvcfg (val d "menvcfg")
    |>.insert .mscratch (val d "mscratch") |>.insert .mtvec (val d "mtvec")
    |>.insert .medeleg (val d "medeleg") |>.insert .satp (val d "satp")
    |>.insert .senvcfg (val d "senvcfg") |>.insert .mepc (val d "mepc")
    |>.insert .mcause (val d "mcause") |>.insert .mtval (val d "mtval")
    |>.insert .mtime (val d "time") |>.insert .mcounteren ((val d "mcounteren").setWidth 32)
    |>.insert .pmpcfg_n (cfgOf d) |>.insert .pmpaddr_n (paOf d)
    |>.insert .mhartid (val d "mhartid") |>.insert .nextPC d.pc.toBitVec
    /- NOT observed -/
    |>.insert .mtimecmp 0#64 |>.insert .tlb (Vector.replicate _ none)
    |>.insert .hart_state (.HART_ACTIVE ()) |>.insert .minstretcfg 0#64
    |>.insert .sig_meip 0#1 |>.insert .sig_seip 0#1 |>.insert .elp 0#1 |>.insert .mseccfg 0#64
    |>.insert .htif_tohost_base none |>.insert .pma_regions [ram]

def bootSt (d : Dump) : St :=
  { regs := xs d (bootCsrs d), choiceState := (), mem := memOf d.ram, tags := (), cycleCount := 0,
    sailOutput := #[] }

/-- the program is what the window holds -/
def bytesAt (d : Dump) (lo n : Nat) : List UInt8 := (d.ram.extract lo (lo + n)).data.toList
def programOf (d : Dump) : List UInt8 := bytesAt d 0x400000 0x10000

def bootMc (d : Dump) : Mc := ⟨bootSt d, diskOf d.disk, bytesOf d.out, 0⟩

theorem get_csr (d : Dump) (r : Register) (hx : r ∉ Proven.xregs) (hp : r ≠ .PC) :
    (bootSt d).regs.get? r = (bootCsrs d).get? r := by
  show (xs d (bootCsrs d)).get? r = _
  rw [xs, get_fold _ _ hx, Std.ExtDHashMap.get?_insert, dif_neg (by simpa using Ne.symm hp)]

theorem val_of {d : Dump} {n : String} {v : BitVec 64} (h : eq64 d n v = true) : val d n = v := by
  unfold eq64 at h
  have e := of_decide_eq_true h
  unfold val
  cases hn : d.named n with
  | none => rw [hn] at e; cases e
  | some a => rw [hn] at e; exact Option.some.inj e

theorem noX_there : Proven.xpresent noX := by
  intro r hr
  simp only [Proven.xregs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [noX, Std.ExtDHashMap.contains_insert]

attribute [local irreducible] noX

theorem fold_there (v : Fin 32 → BitVec 64) : ∀ (l : List (Fin 32)) (m : Proven.Regs),
    Proven.xpresent m → Proven.xpresent (l.foldl (fun m i => Proven.xset m i (v i)) m)
  | [], _, h => h
  | _ :: l, _, h => fold_there v l _ (Restricted.Kernel.xpresent_xset h)

theorem boot_there (d : Dump) : Proven.xpresent (xs d (bootCsrs d)) := by
  refine fold_there _ _ _ (Proven.xpresent_insert ?_)
  unfold bootCsrs
  repeat' apply Proven.xpresent_insert
  exact noX_there

/-! ## the lines give `Boot` -/

theorem holds_of (d : Dump) (at_ : Nat) (l : List (BitVec 8)) (bytes : ByteArray)
    (e : bytes = ⟨(l.map UInt8.ofBitVec).toArray⟩)
    (h : d.ram.extract at_ (at_ + bytes.size) = bytes) (inside : at_ + l.length ≤ d.ram.size) :
    ∀ i (hi : i < l.length), (memOf d.ram)[base + at_ + i]? = some l[i] := by
  intro i hi
  have size : bytes.size = l.length := by rw [e]; simp [ByteArray.size]
  have sa : d.ram.data.size = d.ram.size := rfl
  rw [mem_memOf, if_pos (by omega), show base + at_ + i - base = at_ + i by omega]
  have x := congrArg (fun b : ByteArray => b.data[i]?) h
  simp only [ByteArray.data_extract, Array.getElem?_extract, size] at x
  rw [if_pos (by omega), e] at x
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at x
  rw [Array.getElem?_eq_getElem (by omega)] at x
  rw [getElem!_pos d.ram (at_ + i) (by omega)]
  show some (d.ram.data[at_ + i]'(by omega)).toBitVec = some l[i]
  rw [Option.some.inj x]

theorem mem_mapIdx_text (c : Nat × BitVec 8) (h : c ∈ image.code) :
    ∃ i, ∃ hi : i < textBytes.length, c = (0x80000000 + i, textBytes[i]) := by
  obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 h
  exact ⟨i, hi, e.symm⟩

/-- with the numbers as variables: the kernel must not compute with them -/
theorem window_of (d : Dump) (lo n at_ : Nat) (fits : lo + n ≤ d.ram.size) (small : n = winSize)
    (place : at_ = base + lo) :
    (bytesAt d lo n).length = winSize ∧ Holds (bootSt d) at_ (bytesAt d lo n) := by
  have sa : d.ram.data.size = d.ram.size := rfl
  have len : (bytesAt d lo n).length = n := by
    simp only [bytesAt, ByteArray.data_extract, Array.length_toList, Array.size_extract]
    omega
  refine ⟨len.trans small, fun i hi => ?_⟩
  show (memOf d.ram)[at_ + i]? = _
  rw [mem_memOf, if_pos (by omega), show at_ + i - base = lo + i by omega,
    getElem!_pos d.ram _ (by omega)]
  simp only [bytesAt, ByteArray.data_extract, Array.getElem_toList, Array.getElem_extract]
  rfl

theorem input_asked : ({ kernelSetup with blocks := 0 } : Setup) = kernelSetup := rfl

theorem code_of (d : Dump) (size : d.ram.size = 0x2000000) (code : isAt d.ram 0 text = true) :
    ∀ c ∈ image.code, (bootSt d).mem[c.1]? = some c.2 := by
  intro c hc
  obtain ⟨i, hi, e⟩ := mem_mapIdx_text c hc
  subst e
  have small := text_small
  unfold isAt at code
  have := holds_of d 0 textBytes text (by unfold text; rfl) (of_decide_eq_true code)
    (by omega) i hi
  show (memOf d.ram)[0x80000000 + i]? = _
  rwa [show base + 0 + i = 0x80000000 + i by unfold base; omega] at this

/-- the bytes and the place as variables: nothing here may compute them -/
theorem input_of (d : Dump) (l : List UInt8) (at_ off : Nat) (bytes : ByteArray)
    (e : bytes = ⟨l.toArray⟩) (inp : isAt d.ram off bytes = true) (place : at_ = base + off)
    (inside : off + l.length ≤ d.ram.size) : Holds (bootSt d) at_ l := by
  intro i hi
  have same : bytes = ⟨((l.map UInt8.toBitVec).map UInt8.ofBitVec).toArray⟩ := by
    rw [e, List.map_map]
    simp only [show UInt8.ofBitVec ∘ UInt8.toBitVec = id from rfl, List.map_id]
  unfold isAt at inp
  have := holds_of d off (l.map UInt8.toBitVec) bytes same (of_decide_eq_true inp)
    (by rw [List.length_map]; exact inside) i (by rw [List.length_map]; exact hi)
  show (memOf d.ram)[at_ + i]? = _
  rw [place]
  refine this.trans ?_
  rw [List.getElem_map]

theorem input_eq : input = ⟨(encode { kernelSetup with blocks := 0 } regs0).toArray⟩ := by
  unfold input inputBytes
  rw [input_asked, List.map_map]
  simp only [show UInt8.ofBitVec ∘ UInt8.toBitVec = id from rfl, List.map_id]

theorem input_len : (encode { kernelSetup with blocks := 0 } regs0).length ≤ 0x1000 := by
  have h := input_small
  unfold inputBytes at h
  rw [List.length_map] at h
  rw [input_asked]
  exact h

theorem fresh_of (d : Dump) (e : d.out.size = 0) : (bootMc d).out = [] ∧ (bootMc d).round = 0 := by
  refine ⟨?_, rfl⟩
  show bytesOf d.out = []
  have sa : d.out.data.size = d.out.size := rfl
  simp only [bytesOf, Array.toList_eq_nil_iff]
  exact Array.eq_empty_of_size_eq_zero (by omega)

theorem ram_of (d : Dump) (size : d.ram.size = 0x2000000) :
    Present (bootSt d) 0x80000000 0x82000000 := by
  intro i lo hi
  show ((memOf d.ram)[i]?).isSome = true
  rw [mem_memOf, if_pos (by unfold base; omega)]
  rfl

attribute [local irreducible] base memOf xs val bytesAt in
theorem boot_is (d : Dump) (h : All (bootLines d)) :
    BootFor MisaOk image kernelSetup (programOf d) (bootMc d) := by
  simp only [All, bootLines, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at h
  obtain ⟨priv, misa, -, mie0, mprv, sxl, mpp, kept, inh, menv, cfg0, cfg2, there, hart, at_, ram_,
    code, inp, out⟩ := h
  have size : d.ram.size = 0x2000000 := by simpa using ram_
  have misaOk : MisaOk (val d "misa") := by
    simp only [Bool.and_eq_true, beq_iff_eq] at misa
    obtain ⟨-, ⟨⟨⟨⟨c, m⟩, s⟩, u⟩, x⟩⟩ := misa
    exact ⟨c, m, s, u, x⟩
  have pr : d.named "priv" = some 3 := by
    unfold eq64 at priv
    have e := of_decide_eq_true priv
    cases hn : d.named "priv" with
    | none => rw [hn] at e; cases e
    | some a =>
      rw [hn] at e
      have := Option.some.inj e
      exact congrArg some (UInt64.toBitVec_inj.1 (this.trans (by rfl)))
  have off : cfgOf d = Vector.replicate 64 0#8 := by
    apply Vector.ext
    intro i hi
    simp only [cfgOf, Vector.getElem_ofFn, Vector.getElem_replicate, val_of cfg0, val_of cfg2]
    repeat' split
    all_goals simp
  have g : ∀ (q : Register) (v : RegisterType q), q ∉ Proven.xregs → q ≠ .PC →
      (bootCsrs d).get? q = some v → (bootSt d).regs.get? q = some v :=
    fun q v a b e => (get_csr d q a b).trans e
  have csr : ∀ (q : Register) (v : RegisterType q), q ∉ Proven.xregs → q ≠ .PC →
      (bootCsrs d).get? q = some v → (bootSt d).regs.get? q = some v := g
  have pcv : (bootSt d).regs.get? .PC = some at_start := by
    show (xs d (bootCsrs d)).get? .PC = _
    rw [xs, get_fold _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
    rw [show d.pc.toBitVec = at_start by simpa using at_]
  have look : ∀ (q : Register) (v : RegisterType q), q ∉ Proven.xregs → q ≠ .PC →
      (bootCsrs d).get? q = some v → (bootSt d).regs.get? q = some v := csr
  /- `Rep` speaks of the state with `menvcfg` 0, as the start code leaves it -/
  have lookN : ∀ (q : Register) (v : RegisterType q), q ∉ Register.menvcfg :: Proven.xregs →
      q ≠ .PC → (bootCsrs d).get? q = some v → (noMenv (bootSt d)).regs.get? q = some v :=
    fun q v a b e => by
      have n : Register.menvcfg ≠ q := fun h => a (h ▸ List.mem_cons_self ..)
      exact (noMenv_get _ _ n).trans (look q v (fun h => a (List.mem_cons_of_mem _ h)) b e)
  have mach : Mach (noMenv (bootSt d)) (val d "mstatus") := by
    refine
      { priv := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert, pr])
        hart := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        misa := ⟨val d "misa", lookN _ _ (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert]), misaOk⟩
        mstatus := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        mie0 := by simpa using mie0
        mprv := by simpa using mprv
        sxl := by simpa using sxl
        mcountinhibit := lookN _ _ (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert, val_of inh])
        minstretcfg := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        minstret := ⟨_, lookN .minstret (val d "minstret") (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])⟩
        mideleg := ⟨_, lookN .mideleg (val d "mideleg") (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])⟩
        mip := ⟨_, lookN .mip (val d "mip") (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])⟩
        mie := ⟨_, lookN .mie (val d "mie") (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])⟩
        sig_meip := ⟨_, lookN .sig_meip 0#1 (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])⟩
        sig_seip := ⟨_, lookN .sig_seip 0#1 (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])⟩
        elp := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        mseccfg := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        htif := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        pma := lookN _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
        xs := Proven.xpresent_insert (boot_there d) }
  let a : A :=
    { m := val d "mstatus", pc := at_start, x := Proven.xval (noMenv (bootSt d)).regs, mem := memOf d.ram,
      mscratch := val d "mscratch", mtvec := val d "mtvec", medeleg := val d "medeleg",
      mideleg := val d "mideleg", satp := val d "satp", senvcfg := val d "senvcfg", mepc := val d "mepc",
      mcause := val d "mcause", mtval := val d "mtval", mtime := val d "time", mtimecmp := 0#64,
      cfg := cfgOf d, pa := paOf d, tlb := Vector.replicate _ none, mip := val d "mip",
      mie := val d "mie", minstret := val d "minstret",
      mcounteren := (val d "mcounteren").setWidth 32, rest := fun r => (noMenv (bootSt d)).regs.get? r }
  have reg : ∀ (q : Register) (v : RegisterType q), q ∉ Proven.xregs → q ≠ .PC →
      (bootCsrs d).get? q = some v → (bootSt d).regs.get? q = some v := csr
  have rep : Rep (noMenv (bootSt d)) a := by
    refine ⟨⟨mach, fun _ => rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ⟨at_start, ?_⟩, fun _ _ => rfl⟩, (noMenv_get _ _ (by decide)).trans pcv⟩
    all_goals first
      | exact Std.ExtDHashMap.get?_insert_self
      | refine lookN _ _ (by decide) (by decide) ?_
        simp [a, bootCsrs, Std.ExtDHashMap.get?_insert,
          show d.pc.toBitVec = at_start by simpa using at_]
  refine
    { misa := ⟨val d "misa", reg _ _ (by decide) (by decide)
        (by simp [bootCsrs, Std.ExtDHashMap.get?_insert]), misaOk⟩
      menv := by
        simp only [Bool.and_eq_true, beq_iff_eq] at menv
        exact ⟨val d "menvcfg", reg _ _ (by decide) (by decide)
          (by simp [bootCsrs, Std.ExtDHashMap.get?_insert]), menv.2⟩
      machine := ⟨a, rep, fun i hi => by
        show (cfgOf d)[i]! = 0#8
        rw [off, getElem!_pos _ i hi, Vector.getElem_replicate], by simpa using mpp, by simpa using kept⟩
      hart0 := reg _ _ (by decide) (by decide)
        (by simp [bootCsrs, Std.ExtDHashMap.get?_insert, val_of hart])
      at_start := pcv
      code := code_of d size code
      input := input_of d _ _ 0x100000 input input_eq inp (by unfold base; decide)
        (by rw [size]; exact Nat.le_trans (Nat.add_le_add_left input_len _) (by decide))
      window := window_of d 0x400000 0x10000 Kernel.window (by rw [size]; decide) (by decide)
        (by unfold base; decide)
      devices := ⟨Or.inr (by decide), Or.inr (by decide), fun b e => ?_⟩
      fresh := fresh_of d (of_decide_eq_true out)
      ram := ram_of d size }
  · have x : (bootMc d).s.regs.get? .htif_tohost_base = some none :=
      reg _ _ (by decide) (by decide) (by simp [bootCsrs, Std.ExtDHashMap.get?_insert])
    cases x.symm.trans e

#print axioms boot_is

end Real
