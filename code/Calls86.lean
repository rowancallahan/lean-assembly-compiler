-- SPDX-License-Identifier: GPL-2.0-only
import Bytes
import X86K.XRelease
import Nano.Expr.EvSem
/-! # The base calls a program of nano: it is started as nano's theorem wants it, and what it leaves is what proofs/Machine.lean says -/
namespace Bytes
open Proven.Top Proven.Top.Alloc X86K Code Asm JT NanoMain ExprSpec
/-- **what a compiled program gives for an input**, by the meaning that nano's theorem gives to its text: an output, or nothing if the memory or a buffer is too small for it -/
noncomputable def semOf (src : List UInt8) (comp : CompiledA) (x : List UInt8) : Option (List UInt8) :=
  if TOP - WORK < memoryNeeded comp x then none else match pOf src with
    | none => none
    | some p => match Sem κC p x with | .ok l => some l | .error _ => none
/-- **the 17 programs in the memory**: `src k` is the text, `comp k` what nano's compiler makes of it, and its bytes lie at `P.at' k`, behind the base's own code and tables and before its memory -/
structure Programs (P : Progs) (src : Nat → List UInt8) (comp : Nat → CompiledA) (code : UInt64 → Option UInt8) : Prop where
  made : ∀ k < 17, compileNanoX86 (SrcC.mk (src k)) = some (comp k)
  sem : ∀ k < 17, P.sem k = semOf (src k) (comp k)
  low : ∀ k < 17, FONTS + 0x11000 ≤ (P.at' k).toNat ∧ (P.at' k).toNat % 4 = 0
  high : ∀ k < 17, (P.at' k).toNat + (comp k).code.length ≤ Code.W
  bytes : ∀ k < 17, ∀ i (h : i < (comp k).code.length), code (P.at' k + i.toUInt64) = some (comp k).code[i]
theorem parsed {src comp} (h : compileNanoX86 (SrcC.mk src) = some comp) : ∃ p, pOf src = some p := by
  unfold compileNanoX86 compileGen at h; split at h
  · rename_i hc
    obtain ⟨p, _, _, hp⟩ := src_prog (genOKG_x86 (M := x86K) (X := X86Executable) (W := X86Writable) src hc.1).1 hc.2
    exact ⟨p, hp⟩
  · cases h
theorem back_low : START ≤ lab back ∧ lab back + 4 ≤ TABLE ∧ lab back % 4 = 0 := by decide +kernel
/-- the machine with nothing loaded but this program -/
def alone (s : X86KState) (a n : Nat) : X86KState := { s with code := fun x => if a ≤ x.toNat ∧ x.toNat < a + n then s.code x else none }
def callOf (n o : Nat) : Call := ⟨place back, UInt64.ofNat Code.W, n, UInt64.ofNat WORK, TOP - WORK, UInt64.ofNat o, 2097152⟩
theorem read_mem (o : Proven.Top.MachineState) (a : UInt64) (l : List UInt8) (h : ∀ i (hi : i < l.length), o.memory (a + i.toUInt64) = some l[i]) : readMemory o a l.length = some l := by
  unfold readMemory
  have : ∀ (l : List UInt8) (k : Nat), (∀ i (hi : i < l.length), o.memory (a + (k + i).toUInt64) = some l[i]) → (List.range' k l.length).mapM (fun j => o.memory (a + j.toUInt64)) = some l := by
    intro l; induction l with
    | nil => intro k _; rfl
    | cons b l ih =>
      intro k h; rw [List.length_cons, List.range'_succ, List.mapM_cons, show o.memory (a + k.toUInt64) = some b from h 0 (by simp), ih (k + 1) fun i hi => by have := h (i + 1) (by simp; omega); rw [show k + 1 + i = k + (i + 1) by omega]; simpa using this]; rfl
  rw [List.range_eq_range']; exact this l 0 (by simpa using h)
theorem un (n : Nat) (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by simp; omega
theorem add_off (a i : Nat) : UInt64.ofNat a + i.toUInt64 = UInt64.ofNat (a + i) := by apply UInt64.toNat_inj.1; simp
/-- what this machine shows of the memory that belongs to the base -/
theorem shows {s : X86KState} (h : Room s) {p n : Nat} (hp : FONTS + 0x11000 ≤ p ∧ p + n ≤ Code.W) {a : Nat} (o : Own a) : (x86K.observe (alone s p n)).memory (UInt64.ofNat a) = s.core.data.dmem[BitVec.ofNat 64 a]? ∧ (alone s p n).code (UInt64.ofNat a) = none ∧ (s.core.data.dmem[BitVec.ofNat 64 a]?).isSome := by
  have l : a < 2 ^ 64 := by simp only [Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP] at o; omega
  have g : (alone s p n).code (UInt64.ofNat a) = none := by
    show (if _ then _ else _) = _; rw [if_neg]; rw [un a l]; simp only [Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP] at *; omega
  refine ⟨?_, g, (h.own a l).2 o⟩
  show (match (alone s p n).code (UInt64.ofNat a) with | some b => some b | none => _) = _; rw [g]; rfl
/-- what a call is to have, in `c`: the registers as nano wants them -/
structure Called (c : Cpu) (n o : Nat) : Prop where
  small : n ≤ 1048576
  input : c.reg 7 = UInt64.ofNat Code.W
  length : c.reg 6 = UInt64.ofNat n
  work : c.reg 2 = UInt64.ofNat WORK
  top : c.reg 4 = UInt64.ofNat TOP
  output : c.reg 8 = UInt64.ofNat o
  place : o = Code.W + 0x200000 ∨ o = REC
  back : c.reg 15 = Asm.place back
theorem Called.own {c n o} (h : Called c n o) : ∀ a, (Code.W ≤ a ∧ a < Code.W + n) ∨ (o ≤ a ∧ a < o + 2097152) ∨ (WORK ≤ a ∧ a < WORK + (TOP - WORK)) → Own a := fun a q => by
  have := h.small; have := h.place; simp only [Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP, REC] at *; omega
theorem place_nat : (place back).toNat = lab back := by unfold place; exact un _ (by have := back_low; simp only [START, TABLE] at this; exact Nat.lt_of_lt_of_le (by omega : lab Code.back < 0x80002000) (by decide))
theorem started {s : X86KState} {P src comp c k n o} (h : Room s) (hP : Programs P src comp s.code) (hk : k < 17) (r : ∀ k < 16, rg s.core.data k = c.reg k) (m : memOf s = c.mem) (pc : UInt64.ofBitVec s.core.pc.toBitVec = P.at' k) (C : Called c n o) :
    let s0 := alone s (P.at' k).toNat (comp k).code.length
    StartCorrect x86K s0 (callOf n o) (comp k).code (Base.slice c.mem Code.W n) ∧ LoaderMaps (machine := x86K) X86Executable X86Writable s0 (callOf n o) (comp k).code := by
  intro s0
  have lo := hP.low k hk; have hi := hP.high k hk; have sm := C.small; have bl := back_low; have pl := place_nat; have cp := C.place
  have len : (Base.slice c.mem Code.W n).length = n := by simp [Base.slice]
  have pcn : (x86K.observe s0).programCounter = P.at' k := pc
  have cd : ∀ i (hi : i < (comp k).code.length), s0.code (P.at' k + i.toUInt64) = some (comp k).code[i] := fun i q => by
    have e : (P.at' k + i.toUInt64).toNat = (P.at' k).toNat + i := by
      rw [UInt64.toNat_add]; simp only [Code.W] at hi; simp; omega
    show (if _ then _ else _) = _; rw [if_pos (by rw [e]; omega)]; exact hP.bytes k hk i q
  have sh := fun a (o : Own a) => shows h ⟨lo.1, hi⟩ o
  have on := C.own
  have oo : (UInt64.ofNat o).toNat = o := un _ (by simp only [Code.W, REC] at cp; omega)
  refine ⟨⟨trivial, ?_, ?_, len.symm, by rw [len]; exact sm, ?_, ?_, ?_, ?_, ?_, ?_, by rw [pcn]; exact lo.2, ?_, (by decide : (UInt64.ofNat WORK).toNat % 8 = 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [pcn]; refine read_mem _ _ _ fun i q => ?_
    show (match s0.code _ with | some b => some b | none => _) = _; rw [cd i q]
  · refine read_mem _ _ _ fun i q => ?_
    rw [len] at q; rw [show (callOf n o).inputAddress = UInt64.ofNat Code.W from rfl, add_off]
    have o' : Own (Code.W + i) := on _ (.inl ⟨by omega, by omega⟩)
    rw [(sh _ o').1, dm h o' (by simp only [Code.W, LIMIT]; omega), m]; simp [Base.slice]
  · exact (r 15 (by decide)).trans C.back
  · exact (r 7 (by decide)).trans C.input
  · rw [len]; exact (r 6 (by decide)).trans C.length
  · exact (r 2 (by decide)).trans C.work
  · exact (r 4 (by decide)).trans (C.top.trans (by decide : UInt64.ofNat TOP = UInt64.ofNat WORK + (TOP - WORK).toUInt64))
  · exact (r 8 (by decide)).trans C.output
  · show (place back).toNat % 4 = 0; rw [pl]; exact bl.2.2
  · rw [pcn]; show _ ∨ _; simp only; rw [show (callOf n o).returnAddress = place back from rfl, pl]; simp only [TABLE, FONTS] at *; omega
  · show 0x80000000 ≤ (place back).toNat ∧ (place back).toNat + 4 ≤ 0xC0000000; rw [pl]; simp only [START, TABLE] at bl; omega
  · show (match s0.code (place back) with | some b => some b | none => s.core.data.dmem[(place back).toBitVec]?) = none
    have g : s0.code (place back) = none := by show (if _ then _ else _) = _; rw [if_neg]; rw [pl]; simp only [TABLE, FONTS] at *; omega
    rw [g]; dsimp only
    have e : (place back).toBitVec = BitVec.ofNat 64 (lab back) := by rw [← pl]; simp
    rw [e, ← Option.not_isSome_iff_eq_none, h.own _ (by simp only [TABLE] at bl; omega)]
    simp only [START, Own, canRead, TABLE, FONTS, Code.W, LIMIT, WORK, TOP] at *; omega
  · rw [pcn]; intro b hb; simp only [Call.blocks, callOf, List.mem_cons, List.not_mem_nil, or_false] at hb
    show 0x80000000 ≤ _ ∧ _ ≤ 0xC0000000
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp only
    · rw [un _ (by decide)]; simp only [Code.W]; omega
    · rw [oo]; simp only [Code.W, REC] at cp; omega
    · decide
    · simp only [FONTS, Code.W] at *; omega
  · rw [pcn]; simp only [Call.blocks, callOf, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Proven.Top.Apart, oo, un Code.W (by decide), un WORK (by decide)]
    simp only [FONTS, Code.W, WORK, TOP, REC] at *
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by simp, .nil⟩
  · intro i q; have o' : Own (o + i) := on _ (.inr (.inl ⟨by omega, by have : i < 2097152 := q; omega⟩))
    rw [show (callOf n o).outputAddress = UInt64.ofNat o from rfl, add_off, (sh _ o').1]; exact (sh _ o').2.2
  · intro i q; have o' : Own (WORK + i) := on _ (.inr (.inr ⟨by omega, by have : i < TOP - WORK := q; omega⟩))
    rw [show (callOf n o).workAddress = UInt64.ofNat WORK from rfl, add_off, (sh _ o').1]; exact (sh _ o').2.2
  · rw [pcn]; intro a a1 a2
    have := cd (a - (P.at' k).toNat) (by omega)
    rw [show P.at' k + (a - (P.at' k).toNat).toUInt64 = UInt64.ofNat a by apply UInt64.toNat_inj.1; simp only [Code.W] at hi; rw [UInt64.toNat_add]; simp; omega] at this
    show (s0.code _).isSome = true; rw [this]; rfl
  · intro a q
    have o' : Own a := on a (by simp only [callOf, oo, un Code.W (by decide), un WORK (by decide)] at q; exact q)
    exact ⟨(sh a o').2.2, (sh a o').2.1⟩
/-- the registers and the memory of a state of Kraken -/
def cpuOf (s : X86KState) : Cpu := ⟨fun k => rg s.core.data k, none, memOf s⟩
theorem land {s n} (h : Room s) (pl : isPlace n) (e : UInt64.ofBitVec s.core.pc.toBitVec = Asm.place n) : Is s (behind n) (cpuOf s) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (by unfold isPlace at pl; exact pl)
  obtain ⟨pre, r⟩ := behind_at n _ _ _ hq
  refine ⟨h, ⟨pre, q, by unfold behind; exact r, ?_⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  unfold Asm.place at e; rw [hq] at e; exact Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 e)
theorem cb (l : List UInt8) (o : Nat) (s : Proven.Top.MachineState) (h : readMemory s (UInt64.ofNat o) l.length = some l) : ∀ i (q : i < l.length), s.memory (UInt64.ofNat (o + i)) = some l[i] := by
  have g : ∀ (l : List UInt8) (k : Nat), (List.range' k l.length).mapM (fun j => s.memory (UInt64.ofNat o + j.toUInt64)) = some l → ∀ i (q : i < l.length), s.memory (UInt64.ofNat (o + (k + i))) = some l[i] := by
    intro l; induction l with
    | nil => intro k _ i q; cases q
    | cons b l ih =>
      intro k h i q; rw [List.length_cons, List.range'_succ, List.mapM_cons] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, List.cons.injEq] at h
      obtain ⟨x, h1, y, h2, rfl, rfl⟩ := h
      cases i with
      | zero => rw [add_off] at h1; exact h1
      | succ i => have := ih (k + 1) h2 i (by simpa using q); rw [show k + (i + 1) = k + 1 + i by omega]; exact this
  intro i q; unfold readMemory at h; rw [List.range_eq_range'] at h; have := g l 0 h i q; rwa [Nat.zero_add] at this
/-- **a call of a program**, on all of the memory: it comes back to the label `back`, and what it has done is `Ran` -/
theorem called {s : X86KState} {P src comp c k n o} (h : Room s) (hP : Programs P src comp s.code) (hk : k < 17) (r : ∀ k < 16, rg s.core.data k = c.reg k) (m : memOf s = c.mem) (pc : UInt64.ofBitVec s.core.pc.toBitVec = P.at' k) (C : Called c n o) :
    ∃ s', Runs x86K s s' ∧ s'.code = s.code ∧ Is s' (behind back) (cpuOf s') ∧ Ran P k n o c (cpuOf s') := by
  obtain ⟨sc, lm⟩ := started h hP hk r m pc C
  have oo : (UInt64.ofNat o).toNat = o := un _ (by have := C.place; simp only [Code.W, REC] at this; omega)
  have lo := hP.low k hk; have hi := hP.high k hk
  generalize hs0 : alone s (P.at' k).toNat (comp k).code.length = s0 at sc lm
  have P0 : Part.Of (fun _ => none) s0 s := by
    subst hs0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a b g => (by change (if _ then _ else _) = _ at g; split at g; exact g; cases g), fun a => by simp [alone]⟩
  have O := C_outcome_release_x86K (src k) (comp k) _ s0 _ ⟨hP.made k hk, sc, lm⟩
  -- what holds after every end: the memory outside the work memory and the output `l` is as before
  have fin : ∀ (s1 : X86KState) (l : List UInt8), l.length ≤ 2097152 → Runs x86K s0 s1 → (x86K.observe s1).programCounter = Asm.place back → readMemory (x86K.observe s1) (UInt64.ofNat o) l.length = some l →
      (∀ a, Outside a (UInt64.ofNat o, l.length) → Outside a (UInt64.ofNat WORK, TOP - WORK) → (x86K.observe s1).memory a = (x86K.observe s0).memory a) →
      ∃ s', Runs x86K s s' ∧ s'.code = s.code ∧ Is s' (behind back) (cpuOf s') ∧ (cpuOf s').mem = Base.write c.mem o l ∧ ∀ k < 16, (cpuOf s').reg k = (x86K.observe s1).register k := by
    intro s1 l len e1 e2 e3 e4
    obtain ⟨s', g1, g2, g3, g4, g5⟩ := P0.runs e1
    have dm1 : ∀ a : BitVec 64, s'.core.data.dmem[a]? = s1.core.data.dmem[a]? := fun a => by rw [g2.data a]; simp
    have d0 : ∀ a : BitVec 64, s0.core.data.dmem[a]? = s.core.data.dmem[a]? := fun a => by subst hs0; rfl
    have R' : Room s' := ⟨fun x hx i q => by rw [g4]; exact h.base x hx i q, fun a q => by rw [dm1, g5, d0]; exact h.own a q⟩
    refine ⟨s', g1, g4, land R' (by decide +kernel) (by rw [g2.pc]; exact e2), ?_, fun k hk => ?_⟩
    · show memOf s' = _; rw [← m]; funext a; unfold memOf Base.write
      by_cases hl : a < LIMIT
      rotate_left; simp only [hl, if_false]; rw [if_neg (by have := C.place; simp only [Code.W, REC, LIMIT] at *; omega)]
      simp only [hl, if_true]; rw [dm1]
      by_cases ow : Own a
      rotate_left
      · have n1 : s1.core.data.dmem[BitVec.ofNat 64 a]? = none := by rw [← Option.not_isSome_iff_eq_none, g5, d0, h.own a (by simp only [LIMIT] at hl; omega)]; exact ow
        have n0 : s.core.data.dmem[BitVec.ofNat 64 a]? = none := by rw [← Option.not_isSome_iff_eq_none, h.own a (by simp only [LIMIT] at hl; omega)]; exact ow
        rw [n1, n0, if_neg]; intro q; exact ow (C.own a (.inr (.inl (by omega))))
      have cn : s1.code (UInt64.ofNat a) = none := by rw [g3]; subst hs0; exact (shows h ⟨lo.1, hi⟩ ow).2.1
      have ob : (x86K.observe s1).memory (UInt64.ofNat a) = s1.core.data.dmem[BitVec.ofNat 64 a]? := by show (match s1.code _ with | some b => some b | none => _) = _; rw [cn]; rfl
      have an := un a (by simp only [LIMIT] at hl; omega)
      rw [← ob]; split
      · rename_i q; have := cb l o _ e3 (a - o) (by omega); rw [show o + (a - o) = a by omega] at this; rw [this]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a - o < l.length by omega)]
      · rename_i q
        rw [e4 _ (by unfold Outside; rw [an]; dsimp only; rw [oo]; omega) (by unfold Outside; rw [an]; left; simp only [LIMIT] at hl; exact Nat.lt_trans hl (by decide))]
        subst hs0; rw [(shows h ⟨lo.1, hi⟩ ow).1]
    · show rg s'.core.data k = (if k < 16 then _ else _); rw [if_pos hk]; unfold rg; rw [g2.regs]
  have none' : ∀ s1 st, StopsWith x86K st s0 (callOf n o) s1 → (st = 0xFFFFFFFFFFFFFFFF ∨ st = 0xFFFFFFFFFFFFFFFE) → P.sem k (Base.slice c.mem Code.W n) = none → ∃ s', Runs x86K s s' ∧ s'.code = s.code ∧ Is s' (behind back) (cpuOf s') ∧ Ran P k n o c (cpuOf s') := by
    intro s1 st ⟨e1, e2, e3, e4, e5, _⟩ hst hn
    obtain ⟨s', a1, a2, a3, a4, a5⟩ := fin s1 [] (by simp) e1 e2 rfl (fun a _ w => e5 a w)
    refine ⟨s', a1, a2, a3, ?_⟩; unfold Ran; rw [hn]
    exact ⟨a4.trans (write_nil _ _), by rw [a5 7 (by decide)]; change (x86K.observe s1).register 7 = _ at e3; rw [e3]; exact hst⟩
  by_cases room : TOP - WORK < memoryNeeded (comp k) (Base.slice c.mem Code.W n)
  · obtain ⟨s1, e⟩ := O.1 room
    exact none' s1 _ e (.inl rfl) (by rw [hP.sem k hk, semOf, if_pos room])
  · obtain ⟨p, hp⟩ := parsed (hP.made k hk)
    obtain ⟨O1, O2⟩ := O.2 (Nat.le_of_not_lt room) p hp
    rcases hs : Sem κC p (Base.slice c.mem Code.W n) with e | l
    · cases e with
      | cap => obtain ⟨s1, e⟩ := O1 hs; exact none' s1 _ e (.inr rfl) (by rw [hP.sem k hk, semOf, if_neg room, hp]; simp only [hs])
      | stuck => exact absurd hs (sem_not_stuck hp κC _)
    · obtain ⟨len, O3⟩ := O2 l hs
      obtain ⟨s1, e1, e2, e3, e4, e5, e6, _⟩ := O3 len
      obtain ⟨s', a1, a2, a3, a4, a5⟩ := fin s1 l len e1 e2 e4 e6
      refine ⟨s', a1, a2, a3, ?_⟩; unfold Ran; rw [show P.sem k _ = some l by rw [hP.sem k hk, semOf, if_neg room, hp]; simp only [hs]]
      exact ⟨len, a4, (a5 7 (by decide)).trans e3, (a5 6 (by decide)).trans (e5.trans (by simp))⟩
end Bytes
#print axioms Bytes.called
