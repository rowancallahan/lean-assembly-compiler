-- SPDX-License-Identifier: GPL-2.0-only
import Clean
/-! # cr0, cr3, cr4, EFER, SYSENTER_CS: what Level.lean says of them is so in the model -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {s : St} {l l' : Level.State U} {ip : BitVec 64}
/-- `u` shows `l`, but for six flags: after `mov` to a control register CF, PF, AF, ZF, SF and OF may be anything (2B, MOV to control registers). Level.lean leaves them as they were -/
def ShowsBut (u : St) (ip : BitVec 64) (l : Level.State U) : Prop := ∃ f, Shows u ip { l with at' := { l.at' with flags := f } }
theorem cr_shows {c : Register} {v u : St} (hc : c = .CR0 ∨ c = .CR3 ∨ c = .CR4) (o : Only c v u) (m : v.regs .cur_mode = .LongMode) (h : Shows v ip l) :
    ShowsBut u ip { l with rights := { l.rights with cr0 := (u.regs .CR0).toNat, cr3 := (u.regs .CR3).toNat, cr4 := (u.regs .CR4).toNat } } := by
  have n (r : Register) (d : dull r = false) (a : r ≠ .CR0 ∧ r ≠ .CR3 ∧ r ≠ .CR4) (e : r ≠ .ptc) : u.regs r = v.regs r := o.2 r d (by rcases hc with rfl | rfl | rfl <;> simp_all) e
  have sg {i : Nat} {g : Level.Seg} (q : SegIs v i g) : SegIs u i g := by rw [SegIs, n .SegReg rfl (by decide) (by decide), n .SegCache rfl (by decide) (by decide)]; exact q
  refine ⟨u.rf.toNat, ?_⟩
  exact { rip := h.rip, cs := by rw [n .SegReg rfl (by decide) (by decide)]; exact h.cs, ss := by rw [n .SegReg rfl (by decide) (by decide)]; exact h.ss
          rsp := by rw [gpr, n .GPR rfl (by decide) (by decide)]; exact h.rsp
          flags := (flags_are _ _ (by rw [n .cur_mode rfl (by decide) (by decide)]; exact m)).2 rfl
          ring := by rw [n .cur_cpl rfl (by decide) (by decide)]; exact h.ring
          mem := by rw [o.1]; exact h.mem
          cr0 := rfl, cr3 := rfl, cr4 := rfl
          efer := by rw [n .EFER rfl (by decide) (by decide)]; exact h.efer
          gdt := by rw [n .GDTR_base rfl (by decide) (by decide), n .GDTR_limit rfl (by decide) (by decide)]; exact h.gdt
          idt := by rw [n .IDTR_base rfl (by decide) (by decide), n .IDTR_limit rfl (by decide) (by decide)]; exact h.idt
          tss := by rw [n .TR_base rfl (by decide) (by decide), n .TR_limit rfl (by decide) (by decide)]; exact h.tss
          dr7 := by rw [n .DR7 rfl (by decide) (by decide)]; exact h.dr7
          ds := sg h.ds, es := sg h.es, fs := sg h.fs, gs := sg h.gs }
/-- the instruction `mov` to the control register `n` has been read; it takes `x` from the register `rm`. The machine then is `v`, and shows `l`; `R` is what else we know of it -/
def Reads (R : St → Prop) (pfx : Prefixes) (n rm : Nat) (x ip : BitVec 64) (l : Level.State U) (s : St) : Prop :=
  Runs (decode_mov_cr pfx) (fun a v => (a = (n, rm)) ∧ (Plain v) ∧ (gpr v rm = x) ∧ (v.regs .in_vmx_root = false) ∧ ((v.regs .SegCache)[1]!.seg_l = 1#1) ∧ (Shows v ip l) ∧ (R v)) (fun _ _ => False) s
theorem bit_zero (x : BitVec 64) (i : Nat) (h : i < 64) : (BitVec.access x i = 0#1) = (Level.bit i x.toNat = false) := by rw [not_one, access_eq _ _ h, Bool.not_eq_true]
theorem high (x : BitVec 64) (h : x.toNat < 2 ^ 32) : x &&& 0xFFFFFFFF00000000#64 = 0#64 := by
  have c : ∀ j, j < 32 → (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD j = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro j _
  rw [BitVec.getLsbD_and]
  by_cases a : j < 32
  · simp [-BitVec.getLsbD_eq_getElem, c j a]
  · have : x.getLsbD j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [-BitVec.getLsbD_eq_getElem, this]
theorem et (x : BitVec 64) (h : x &&& 0xE005003F#64 = x) (b : Level.bit 4 x.toNat = true) : (x &&& 0xE005003F#64) ||| 0x10#64 = x := by
  rw [h]; apply BitVec.eq_of_getLsbD_eq; intro j hj
  have c : ∀ j, j < 64 → j ≠ 4 → (0x10#64 : BitVec 64).getLsbD j = false := by decide
  rw [BitVec.getLsbD_or]
  by_cases a : j = 4
  · subst a; rw [bit_eq] at b; simp [-BitVec.getLsbD_eq_getElem, b]
  · simp [-BitVec.getLsbD_eq_getElem, c j hj a]
/-- **`mov cr0, x`**: if Level.lean says that it goes to `l'`, so it is in the model. (That LME, bit 8 of EFER, is on, is true in 64-bit mode) -/
theorem cr0_agrees (pfx : Prefixes) (rm : Nat) (x : BitVec 64) (R : St → Prop) (d : Reads R pfx 0 rm x ip l s) (lme : Level.bit 8 l.rights.efer = true) (g : Level.setCr0 x.toNat l = .goes l') :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => ShowsBut u ip l') (fun _ _ => False) s := by
  unfold Level.setCr0 at g
  obtain ⟨a1, g⟩ := skip g nofun
  obtain ⟨a2, g⟩ := skip g nofun
  obtain ⟨a3, g⟩ := skip g nofun
  simp at a1 a2 a3
  refine mono (cr0_sets pfx rm x ?_ ?_ ?_ (et x ?_ a3.2) (high x (by omega)) (fun v => (Plain v) ∧ (Shows v ip l)) ?_) (fun _ u h => ?_) (fun _ _ h => h)
  · rw [access_eq _ _ (by omega)]; exact a2.1
  · rw [access_eq _ _ (by omega)]; exact a2.2.1
  · rw [bit_zero _ _ (by omega), access_eq _ _ (by omega)]
    cases h : Level.bit 29 x.toNat
    · exact .inl rfl
    · exact .inr (a2.2.2.1 h)
  · rw [← BitVec.toNat_inj, BitVec.toNat_and]; exact a3.1
  · refine mono d (fun a v h => ?_) (fun _ _ h => h)
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := h
    exact ⟨h1, h2, h3, h4, by rw [access_eq _ _ (by omega), ← h6.efer]; exact lme, h5, h2, h6⟩
  · obtain ⟨e, v, ⟨p, h⟩, o, _⟩ := h
    have := cr_shows (.inl rfl) o p.mode h
    rw [e, o.2 .CR3 rfl (by decide) (by decide), o.2 .CR4 rfl (by decide) (by decide), ← h.cr3, ← h.cr4] at this
    cases g; exact this
/-- **`mov cr3, x`**. Besides: if no usable entry of the cache was global, then no old one is left -/
theorem cr3_agrees (pfx : Prefixes) (rm : Nat) (x : BitVec 64) (d : Reads (fun v => NoGlobal (v.regs .ptc)) pfx 3 rm x ip l s) (few : l.rights.phys ≤ 39) (g : Level.setCr3 x.toNat l = .goes l') :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (ShowsBut u ip l') ∧ (∀ m, Known m (u.regs .ptc))) (fun _ _ => False) s := by
  unfold Level.setCr3 at g
  obtain ⟨a1, g⟩ := skip g nofun
  obtain ⟨a2, g⟩ := skip g nofun
  refine mono (cr3_forgets pfx rm x ?_ (fun v => (Plain v) ∧ (Shows v ip l)) ?_) (fun _ u h => ?_) (fun _ _ h => h)
  · exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (n := 2) (by omega) few)
  · refine mono d (fun a v h => ?_) (fun _ _ h => h)
    obtain ⟨h1, h2, h3, _, _, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h7, h2, h6⟩
  · obtain ⟨e, n, v, ⟨p, h⟩, o⟩ := h
    have := cr_shows (.inr (.inl rfl)) o p.mode h
    rw [e, o.2 .CR0 rfl (by decide) (by decide), o.2 .CR4 rfl (by decide) (by decide), ← h.cr0, ← h.cr4] at this
    cases g; exact ⟨this, fun m => known_empty m n⟩
/-- **`mov cr4, x`**, PGE off, without SMEP and SMAP (`low`): the model knows no SMEP, for it bit 20 is a fault. So it says nothing of our second `mov cr4`. Besides: no usable entry of the cache is global any more, if PGE was on before, or if none was -/
theorem cr4_agrees (pfx : Prefixes) (rm : Nat) (x : BitVec 64) (d : Reads (fun v => BitVec.access (v.regs .CR4) 7 = 1#1 ∨ NoGlobal (v.regs .ptc)) pfx 4 rm x ip l s) (low : x.toNat < 2 ^ 11) (off : Level.bit 7 x.toNat = false) (g : Level.setCr4 x.toNat l = .goes l') :
    Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (ShowsBut u ip l') ∧ (NoGlobal (u.regs .ptc))) (fun _ _ => False) s := by
  unfold Level.setCr4 at g
  obtain ⟨_, g⟩ := skip g nofun
  obtain ⟨a2, g⟩ := skip g nofun
  obtain ⟨_, g⟩ := skip g nofun
  have z (i : Nat) (h : 11 ≤ i) : Level.bit i x.toNat = false := by rw [bit_eq]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by omega) h))
  simp at a2
  refine mono (cr4_clean pfx rm x (by rw [bit_zero _ _ (by omega)]; exact off) (by rw [access_eq _ _ (by omega)]; exact a2.1) (by rw [bit_zero _ _ (by omega)]; exact z _ (by omega)) (by rw [bit_zero _ _ (by omega)]; exact z _ (by omega)) low (fun v => (Plain v) ∧ (Shows v ip l)) ?_) (fun _ u h => ?_) (fun _ _ h => h)
  · refine mono d (fun a v h => ?_) (fun _ _ h => h)
    obtain ⟨h1, h2, h3, h4, _, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h7, h2, h6⟩
  · obtain ⟨e, n, v, ⟨p, h⟩, o, _⟩ := h
    have := cr_shows (.inr (.inr rfl)) o p.mode h
    rw [e, o.2 .CR0 rfl (by decide) (by decide), o.2 .CR3 rfl (by decide) (by decide), ← h.cr0, ← h.cr3] at this
    cases g; exact ⟨this, n⟩
/-- the register `r` is not in what `Shows` speaks of -/
def unseen' (r : Register) : Bool := match r with | .LDTR | .LDTR_valid | .IA32_SYSENTER_CS => true | _ => false
theorem shows_set (h : Shows s ip l) (r : Register) (x : RegisterType r) (q : unseen' r = true) (m : s.regs .cur_mode = .LongMode) : Shows (s.set r x) ip l := by
  have n (t : Register) (ht : unseen' t = false) : (s.set r x).regs t = s.regs t := other _ _ _ (by rintro rfl; rw [q] at ht; cases ht)
  have sg {i : Nat} {g : Level.Seg} (w : SegIs s i g) : SegIs (s.set r x) i g := by rw [SegIs, n .SegReg rfl, n .SegCache rfl]; exact w
  have f : (s.set r x).rf = s.rf := by simp only [St.rf]; repeat rw [n _ rfl]
  exact { rip := h.rip, cs := by rw [n .SegReg rfl]; exact h.cs, ss := by rw [n .SegReg rfl]; exact h.ss, rsp := by rw [gpr, n .GPR rfl]; exact h.rsp
          flags := by rw [flags_are _ _ (by rw [n .cur_mode rfl]; exact m), f]; exact (flags_are _ _ m).1 h.flags
          ring := by rw [n .cur_cpl rfl]; exact h.ring
          mem := h.mem
          cr0 := by rw [n .CR0 rfl]; exact h.cr0
          cr3 := by rw [n .CR3 rfl]; exact h.cr3
          cr4 := by rw [n .CR4 rfl]; exact h.cr4
          efer := by rw [n .EFER rfl]; exact h.efer
          gdt := by rw [n .GDTR_base rfl, n .GDTR_limit rfl]; exact h.gdt
          idt := by rw [n .IDTR_base rfl, n .IDTR_limit rfl]; exact h.idt
          tss := by rw [n .TR_base rfl, n .TR_limit rfl]; exact h.tss
          dr7 := by rw [n .DR7 rfl]; exact h.dr7
          ds := sg h.ds, es := sg h.es, fs := sg h.fs, gs := sg h.gs }
theorem shows_efer (h : Shows s ip l) (x : BitVec 64) (m : s.regs .cur_mode = .LongMode) : Shows (s.set .EFER x) ip { l with rights := { l.rights with efer := x.toNat } } := by
  have n (t : Register) (ht : t ≠ .EFER) : (s.set .EFER x).regs t = s.regs t := other _ _ _ (Ne.symm ht)
  have sg {i : Nat} {g : Level.Seg} (w : SegIs s i g) : SegIs (s.set .EFER x) i g := by rw [SegIs, n .SegReg (by decide), n .SegCache (by decide)]; exact w
  have f : (s.set .EFER x).rf = s.rf := by simp only [St.rf]; repeat rw [n _ (by decide)]
  exact { rip := h.rip, cs := by rw [n .SegReg (by decide)]; exact h.cs, ss := by rw [n .SegReg (by decide)]; exact h.ss, rsp := by rw [gpr, n .GPR (by decide)]; exact h.rsp
          flags := by rw [flags_are _ _ (by rw [n .cur_mode (by decide)]; exact m), f]; exact (flags_are _ _ m).1 h.flags
          ring := by rw [n .cur_cpl (by decide)]; exact h.ring
          mem := h.mem
          cr0 := by rw [n .CR0 (by decide)]; exact h.cr0
          cr3 := by rw [n .CR3 (by decide)]; exact h.cr3
          cr4 := by rw [n .CR4 (by decide)]; exact h.cr4
          efer := by rw [same]
          gdt := by rw [n .GDTR_base (by decide), n .GDTR_limit (by decide)]; exact h.gdt
          idt := by rw [n .IDTR_base (by decide), n .IDTR_limit (by decide)]; exact h.idt
          tss := by rw [n .TR_base (by decide), n .TR_limit (by decide)]; exact h.tss
          dr7 := by rw [n .DR7 (by decide)]; exact h.dr7
          ds := sg h.ds, es := sg h.es, fs := sg h.fs, gs := sg h.gs }
theorem same_access {x y : BitVec 64} (i : Nat) (h : i < 64) (e : Level.bit i x.toNat = Level.bit i y.toNat) : BitVec.access x i = BitVec.access y i := by
  have a := access_eq x i h; have b := access_eq y i h; rw [e, ← b] at a
  rcases one (BitVec.access x i) with p | p <;> rcases one (BitVec.access y i) with q | q <;> rw [p, q] at a ⊢ <;> first | exact a.mpr rfl | exact (a.mp rfl).symm
/-- **`wrmsr`** for the two numbers that our code uses: 0xC0000080 is EFER, 0x174 is SYSENTER_CS. ecx, edx, eax say which and what -/
theorem wrmsr_agrees (pfx : Prefixes) (c : BitVec 32) (x : BitVec 64) (h : Shows s ip l) (p : Plain s) (zero : s.regs .cur_cpl = 0)
    (rc : Sail.BitVec.extractLsb (gpr s 1) 31 0 = c) (rx : (Sail.BitVec.extractLsb (gpr s 2) 31 0 +++ Sail.BitVec.extractLsb (gpr s 0) 31 0 : BitVec 64) = x) (g : Level.writeMsr c.toNat x.toNat l = .goes l') :
    Runs (dispatch_2byte_gpr 48 pfx) (fun _ u => (Shows u ip l') ∧ (c = 0x174#32 → u.regs .IA32_SYSENTER_CS = x &&& 0xFFFFFFFF#64)) (fun _ _ => False) s := by
  unfold Level.writeMsr at g
  by_cases e : c.toNat = 0xC0000080
  · rw [ite_eq_left e] at g
    obtain rfl : c = 0xC0000080#32 := BitVec.eq_of_toNat_eq e
    obtain ⟨a1, g⟩ := skip g nofun
    obtain ⟨a2, g⟩ := skip g nofun
    have pg : Level.bit 31 l.rights.cr0 = true := by rw [h.cr0, ← access_eq _ _ (by omega)]; exact p.paging
    simp [pg] at a1 a2
    refine mono (efer_sets pfx x p zero rc rx ?_ (same_access 8 (by omega) (by rw [← h.efer]; exact a1)) (same_access 10 (by omega) (by rw [← h.efer]; exact a2.2))) (fun _ u hu => ?_) (fun _ _ h => h)
    · have w : x &&& 0xD01#64 = x := by rw [← BitVec.toNat_inj, BitVec.toNat_and]; exact a2.1
      rw [← w, BitVec.and_assoc]; simp
    · subst hu; cases g; exact ⟨shows_efer h x p.mode, fun z => absurd z (by decide)⟩
  · rw [ite_eq_right e] at g
    by_cases e : c.toNat = 0x174
    · rw [ite_eq_left e] at g
      obtain rfl : c = 0x174#32 := BitVec.eq_of_toNat_eq e
      refine mono (sysenter_sets pfx x p zero rc rx) (fun _ u hu => ?_) (fun _ _ h => h)
      subst hu; cases g
      have := shows_set h .IA32_SYSENTER_CS (x &&& 0xFFFFFFFF#64) rfl p.mode
      exact ⟨{ this with }, fun _ => by rw [same]⟩
    · rw [ite_eq_right e] at g; cases g
/-- **`lldt` with 0**: there is no local table any more -/
theorem lldt_agrees (x : BitVec 16) (h : Shows s ip l) (p : Plain s) (g : Level.loadLocal x.toNat l = .goes l') :
    Runs (load_system_descriptor x false) (fun _ u => (Shows u ip l') ∧ (u.regs .LDTR_valid = false)) (fun _ _ => False) s := by
  unfold Level.loadLocal at g
  have e : x.toNat % 65536 = x.toNat := Nat.mod_eq_of_lt x.isLt
  rw [e] at g
  split at g
  · rename_i z
    have z : Sail.BitVec.extractLsb x 15 2 = 0#14 := (sel_bits x).1.2 z
    simp [load_system_descriptor, z, zeros, bind', ite']
    cases g
    have := shows_set (shows_set h .LDTR x rfl p.mode) .LDTR_valid false rfl (by rw [other _ _ _ (by decide)]; exact p.mode)
    exact { this with }
  · cases g
end Runs
