-- SPDX-License-Identifier: GPL-2.0-only
import Both
import Load
/-! # The machine of Example.lean at our first instructions, and the same machine in the model: the theorems of Clean.lean, Sets.lean, Busy.lean and Load.lean are not empty -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {U : Type} {s v : St} {ip : BitVec 64} {l l' : Level.State U}
/-! ## One byte of code -/
/-- `v` is `s` but for the place of the next byte and the cache, and that says what the tables say -/
def Beside (m : Tables) (s v : St) : Prop := (v.mem = s.mem) ∧ (Known m (v.regs .ptc)) ∧ (∀ r, r ≠ .ptc → r ≠ .decode_pos → v.regs r = s.regs r)
theorem fetched {m : Tables} {s : St} (h : Sit m s) (x q : BitVec 64) (b : BitVec 8) (g : Leads m s .PT_Execute x q) (e : s.regs .decode_pos = x) (near : x.toNat = (s.regs .insn_start).toNat + 2) (c : canon x) (hb : s.mem q = b) : Next b (Beside m s) s := by
  obtain ⟨r, d, en, al, dd⟩ := g
  have n : single_event_access x 1 acc_ifetch = true := by
    have a : (Sail.BitVec.extractLsb x 11 0).toNat < 4096 := (Sail.BitVec.extractLsb x 11 0).isLt
    simp only [single_event_access]; split
    · rename_i h
      have k : ((BitVec.toNatInt (Sail.BitVec.extractLsb x 11 0)) + 1 ≤b 4096) = true := decide_eq_true (by simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]; omega)
      rw [k] at h; cases h
    · rfl
  have p := h.plain
  unfold Next
  simp [fetch, bind', ite', p.mode, get_seg_base, CS, FS, GS, canon_eq _ _ p, e, c, BitVec.toNatInt, read_mem_linear, linear_acc, n]
  refine ⟨by omega, ?_⟩
  refine translate .PT_Execute s h.tables p _ _ q r d en h.known al dd fun c' hc => ?_
  have p' := p.ptc c'
  rw [read1 _ _ _ _ _ p'.ept p'.a20, get_one]
  have k (t) (h1 : t ≠ .ptc) (h2 : t ≠ .decode_pos) : ((s.set .ptc c').set .decode_pos (BitVec.addInt ((s.set .ptc c').regs .decode_pos) 1)).regs t = s.regs t := by rw [other _ _ _ (Ne.symm h2), other _ _ _ (Ne.symm h1)]
  exact ⟨hb, k, rfl, by rw [other _ _ _ (by decide), Runs.same]; exact hc, k⟩
/-- what `Shows` speaks of is the same -/
theorem Shows.same {u : St} (h : Shows s ip l) (p : Plain s) (k : ∀ r, r ≠ .ptc → r ≠ .decode_pos → u.regs r = s.regs r) (m : u.mem = s.mem) : Shows u ip l := by
  have sg {i : Nat} {g : Level.Seg} (w : SegIs s i g) : SegIs u i g := by rw [SegIs, k .SegReg (by decide) (by decide), k .SegCache (by decide) (by decide)]; exact w
  have f : u.rf = s.rf := by simp only [St.rf]; repeat rw [k _ (by decide) (by decide)]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1⟩ := h
  refine ⟨a1, ?_, ?_, ?_, (flags_are _ _ (by rw [k _ (by decide) (by decide)]; exact p.mode)).2 (by rw [f]; exact (flags_are _ _ p.mode).1 a5), ?_, by rw [m]; exact a7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sg b7, sg b8, sg b9, sg c1⟩
  all_goals first | (rw [gpr, k _ (by decide) (by decide)]; assumption) | (rw [k _ (by decide) (by decide)]; assumption) | (rw [k _ (by decide) (by decide), k _ (by decide) (by decide)]; assumption)
/-- **the processor at a `mov` to a control register**, which our bytes name: then the condition `Reads` of the theorems in Sets.lean holds -/
theorem reads {b : BitVec 8} {x : BitVec 64} (n : Nat) (pfx : Prefixes) (h1 : pfx.has_lock = false) (h2 : pfx.rex_r = 0#1) (h3 : pfx.rex_b = 0#1) (c : Clean s) (sh : Shows s ip l) {m : Tables} (a : At b x (Beside m s) s)
    (e : (n, 0) = (((Sail.BitVec.extractLsb b 5 3).toNat), ((Sail.BitVec.extractLsb b 2 0).toNat))) (hn : n = 0 ∨ n = 3 ∨ n = 4) : Reads (fun v => NoGlobal (v.regs .ptc)) pfx n 0 x ip l s := by
  refine mono (decoded b n 0 _ pfx h1 h2 h3 a.zero a.next e hn) (fun _ v h => ?_) (fun _ _ h => h)
  obtain ⟨e, k, ⟨m, _⟩, cv⟩ := h
  exact ⟨e, (cv c).plain, by rw [gpr, k _ (by decide) (by decide)]; exact a.rax, by rw [k _ (by decide) (by decide)]; exact a.root, by rw [k _ (by decide) (by decide)]; exact a.code, sh.same c.plain k m, (cv c).none⟩
/-! ## The machine -/
/-- `mov cr4, rax`, `mov cr0, rax`, `mov cr3, rax`, one behind the other, at 0x3000 -/
def code : List (Nat × Nat) := [(0x3000, 0x220FC0220FE0220F), (0x3008, 0xD8)]
/-- the machine of Both.lean in ring 0, with this code; `a`, `c`, `d`: rax, rcx, rdx; the instruction begins at `i`, and its third byte is the next one. `s`: all that Level.lean does not name -/
def St.first (s : St) (a c d i : BitVec 64) : St :=
  let t := ((s.before code).set .GPR (vectorUpdate (vectorUpdate (vectorUpdate (Vector.replicate 16 0x5000#64) 0 a) 1 c) 2 d)).set .in_vmx_root false
  ((t.set .SegCache (vectorUpdate (Vector.replicate 6 data) 1 (descOf 0x00AF9B000000FFFF#64))).set .insn_start i).set .decode_pos (i + 2#64)
variable (s : St) (a c d i : BitVec 64)
theorem first_clean : Clean (s.first a c d i) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> simp [St.first, St.before, St.flags, St.ours] <;> decide
  · simp [St.first, St.before, St.flags, St.ours]; decide
  · intro e h; simp [St.first, St.before, St.flags, St.ours] at h
theorem first_ours : Ours (s.first a c d i) (before code) 36 0x6000 0xA000 Level.example'.free :=
  ⟨(first_clean s a c d i).plain, by intro e h; simp [St.first, St.before, St.flags, St.ours] at h, by simp [St.first, St.before, St.flags, St.ours], by simp [St.first, St.before, St.flags, St.ours], by decide, by decide +kernel⟩
theorem first_zero : (s.first a c d i).regs .cur_cpl = 0 := by simp [St.first, St.before, St.flags, St.ours]
theorem first_shown : Shows (s.first a c d i) 0#64 (before code) := by
  have sg (k : Nat) (h : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5) : SegIs (s.first a c d i) k ⟨0x1B, 0, 3⟩ := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [SegIs, St.first, St.before, St.flags, St.ours, vectorUpdate] <;> decide
  have rf : (s.first a c d i).rf.toNat = 2 := by
    have e (x : St) (r : Register) (y) (h : r = .SegReg ∨ r = .GPR ∨ r = .in_vmx_root ∨ r = .SegCache ∨ r = .insn_start ∨ r = .decode_pos) : (x.set r y).rf = x.rf := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [St.rf, other, ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [St.first, St.before]; rw [e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), e _ _ _ (by simp), flags_loaded]; decide
  refine ⟨rfl, ?_, ?_, ?_, (flags_are _ _ (first_clean s a c d i).plain.mode).2 rf, ?_, fun q => rfl, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, sg 3 (by decide), sg 0 (by decide), sg 4 (by decide), sg 5 (by decide)⟩
  all_goals simp [before, Level.machine, Level.rights, St.first, St.before, St.flags, St.ours, gpr, vectorUpdate]
/-- each address below 1 GiB leads to itself, for code too -/
theorem first_leads (x : BitVec 64) (h3 : place x 3 0x6000#64 = 0x6000#64) (h2 : place x 2 0x7000#64 = 0x7000#64) (hx : (0#64 &&& mask 2) ||| (x &&& ~~~ mask 2) = x) : Leads (s.first a c d i).tables (s.first a c d i) .PT_Execute x x := by
  have tb : (s.first a c d i).tables = ⟨fun q => (s.first a c d i).get q 8, 0x6000#64, true⟩ := by simp [St.tables, St.first, St.before, St.flags, St.ours]
  have f : (s.first a c d i).tables.first = 0x6000#64 := by rw [tb]
  have wd (q : BitVec 64) (hq : q.toNat < 2 ^ 53) : ((s.first a c d i).get q 8).toNat = Level.word (Level.memory code) q.toNat := word_eq (first_shown s a c d i).mem q (by omega)
  have e3 : (s.first a c d i).tables.at x 3 0x6000#64 = 0x7067#64 := by rw [Tables.at, h3, tb]; exact BitVec.eq_of_toNat_eq ((wd _ (by decide)).trans (by decide +kernel))
  have e2 : (s.first a c d i).tables.at x 2 0x7000#64 = 0xE3#64 := by rw [Tables.at, h2, tb]; exact BitVec.eq_of_toNat_eq ((wd _ (by decide)).trans (by decide +kernel))
  have b : (s.first a c d i).tables.big = true := by rw [tb]
  have n : (0x7067#64 : BitVec 64) &&& 0xFFFFFFFFFF000#64 = 0x7000#64 := by decide
  have p := Ends.page (m := (s.first a c d i).tables) (x := x) 2 0x7000#64 (combine_rights all_rights 0x7067#64) (by rw [e2]; exact ⟨by decide, by decide, by rw [b]; decide⟩) (by rw [e2]; decide)
  rw [e2] at p
  have q := Ends.next (m := (s.first a c d i).tables) (x := x) 2 0x6000#64 all_rights _ _ _ (by rw [e3]; exact ⟨by decide, by decide, by rw [b]; decide⟩) (by rw [e3]; decide) (by rw [e3, n]; exact p)
  have z : (0xE3#64 : BitVec 64) &&& 0xFFFFFFFFFF000#64 = 0#64 := by decide
  rw [z, hx] at q
  exact ⟨_, _, by rw [f]; exact q, by simp [allowed, first_zero]; try decide, fun w => by cases w⟩
/-- it stands at the third byte of each of the three instructions -/
theorem first_at (b : BitVec 8) (h : (i = 0x3000#64 ∧ b = 0xE0) ∨ (i = 0x3003#64 ∧ b = 0xC0) ∨ (i = 0x3006#64 ∧ b = 0xD8)) : At b a (Beside (s.first a c d i).tables (s.first a c d i)) (s.first a c d i) := by
  have o := first_ours s a c d i
  have sit : Sit (s.first a c d i).tables (s.first a c d i) := ⟨rfl, o.plain, o.known, o.quiet⟩
  refine ⟨first_zero s a c d i, ?_, ?_, ?_, ?_, ?_⟩
  · simp [St.first, gpr, vectorUpdate]
  · simp [St.first]
  · simp [St.first, St.before, St.flags, St.ours]; decide
  · simp [St.first, vectorUpdate]; decide
  · have pos : (s.first a c d i).regs .decode_pos = i + 2#64 := by simp [St.first]
    have st : (s.first a c d i).regs .insn_start = i := by simp [St.first]
    have mem (q : BitVec 64) : (s.first a c d i).mem q = (Level.memory code q.toNat).toBitVec := rfl
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact fetched sit _ _ _ (first_leads _ _ _ _ _ _ (by decide) (by decide) (by decide)) pos (by rw [st]; decide) (by decide) (by rw [mem]; decide +kernel)
/-! ## The examples -/
/-- what the word says: Level.lean goes on, and the new state is as `f` says -/
theorem goes {a : Level.Answer U} (f : Level.State U → Prop) [DecidablePred f] (h : a.has (fun t => decide (f t)) = true) : ∃ l', (a = .goes l') ∧ (f l') := by
  obtain ⟨t, g, w⟩ := Level.has_goes h; exact ⟨t, g, of_decide_eq_true w⟩
attribute [local irreducible] St.first
/-- no lock, no REX prefix -/
def Bare (pfx : Prefixes) : Prop := (pfx.has_lock = false) ∧ (pfx.rex_r = 0#1) ∧ (pfx.rex_b = 0#1)
variable (pfx : Prefixes)
section
variable (bare : Bare pfx)
include bare
/-- `mov cr4, rax` with 0x20, where the number from r14 was -/
theorem both_cr4 : ∃ l', (Level.setCr4 0x20 (before code) = .goes l') ∧ (l'.rights.cr4 = 0x20) ∧ Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => ShowsBut u 0#64 l') (fun _ _ => False) (s.first 0x20 0 0 0x3000) := by
  obtain ⟨l', g, w⟩ := goes (a := Level.setCr4 0x20 (before code)) (fun t => t.rights.cr4 = 0x20) (by decide +kernel)
  have d := reads 4 pfx bare.1 bare.2.1 bare.2.2 (first_clean s _ _ _ _) (first_shown s _ _ _ _) (first_at s 0x20 0 0 0x3000 0xE0 (.inl ⟨rfl, rfl⟩)) (by decide) (by decide)
  exact ⟨l', g, w, mono (cr4_agrees pfx 0 0x20 (mono d (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, .inr h.2.2.2.2.2.2⟩) (fun _ _ h => h)) (by decide) (by decide) g) (fun _ _ h => h.1) (fun _ _ h => h)⟩
/-- `mov cr0, rax` with 0x80010035, where 0x80010033 was -/
theorem both_cr0 : ∃ l', (Level.setCr0 0x80010035 (before code) = .goes l') ∧ (l'.rights.cr0 = 0x80010035) ∧ Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => ShowsBut u 0#64 l') (fun _ _ => False) (s.first 0x80010035 0 0 0x3003) := by
  obtain ⟨l', g, w⟩ := goes (a := Level.setCr0 0x80010035 (before code)) (fun t => t.rights.cr0 = 0x80010035) (by decide +kernel)
  have d := reads 0 pfx bare.1 bare.2.1 bare.2.2 (first_clean s _ _ _ _) (first_shown s _ _ _ _) (first_at s 0x80010035 0 0 0x3003 0xC0 (.inr (.inl ⟨rfl, rfl⟩))) (by decide) (by decide)
  exact ⟨l', g, w, cr0_agrees pfx 0 0x80010035 _ d (by decide) g⟩
/-- `mov cr3, rax` with 0x7000, where 0x6000 was -/
theorem both_cr3 : ∃ l', (Level.setCr3 0x7000 (before code) = .goes l') ∧ (l'.rights.cr3 = 0x7000) ∧ Runs (dispatch_2byte_gpr 34 pfx) (fun _ u => (ShowsBut u 0#64 l') ∧ (∀ m, Known m (u.regs .ptc))) (fun _ _ => False) (s.first 0x7000 0 0 0x3006) := by
  obtain ⟨l', g, w⟩ := goes (a := Level.setCr3 0x7000 (before code)) (fun t => t.rights.cr3 = 0x7000) (by decide +kernel)
  have d := reads 3 pfx bare.1 bare.2.1 bare.2.2 (first_clean s _ _ _ _) (first_shown s _ _ _ _) (first_at s 0x7000 0 0 0x3006 0xD8 (.inr (.inr ⟨rfl, rfl⟩))) (by decide) (by decide)
  exact ⟨l', g, w, cr3_agrees pfx 0 0x7000 d (by decide) g⟩
end
/-- `wrmsr`: 0xD01 into EFER, where 0xD00 was -/
theorem both_efer : ∃ l', (Level.writeMsr 0xC0000080 0xD01 (before code) = .goes l') ∧ (l'.rights.efer = 0xD01) ∧ Runs (dispatch_2byte_gpr 48 pfx) (fun _ u => Shows u 0#64 l') (fun _ _ => False) (s.first 0xD01 0xC0000080 0 0) := by
  obtain ⟨l', g, w⟩ := goes (a := Level.writeMsr 0xC0000080 0xD01 (before code)) (fun t => t.rights.efer = 0xD01) (by decide +kernel)
  exact ⟨l', g, w, mono (wrmsr_agrees pfx 0xC0000080#32 0xD01#64 (first_shown s _ _ _ _) (first_clean s _ _ _ _).plain (first_zero s _ _ _ _) (by simp [St.first, gpr, vectorUpdate]; decide) (by simp [St.first, gpr, vectorUpdate]; decide) g) (fun _ _ h => h.1) (fun _ _ h => h)⟩
/-- `wrmsr`: 0 into SYSENTER_CS -/
theorem both_sysenter : ∃ l', (Level.writeMsr 0x174 0 (before code) = .goes l') ∧ Runs (dispatch_2byte_gpr 48 pfx) (fun _ u => (Shows u 0#64 l') ∧ (u.regs .IA32_SYSENTER_CS = 0#64)) (fun _ _ => False) (s.first 0 0x174 0 0) := by
  obtain ⟨l', g, _⟩ := goes (a := Level.writeMsr 0x174 0 (before code)) (fun t => t.rights.sysenter = 0) (by decide +kernel)
  exact ⟨l', g, mono (wrmsr_agrees pfx 0x174#32 0#64 (first_shown s _ _ _ _) (first_clean s _ _ _ _).plain (first_zero s _ _ _ _) (by simp [St.first, gpr, vectorUpdate]; try decide) (by simp [St.first, gpr, vectorUpdate]; try decide) g) (fun _ _ h => ⟨h.1, h.2 rfl⟩) (fun _ _ h => h)⟩
/-- `lldt` with 0 -/
theorem both_lldt : ∃ l', (Level.loadLocal 0 (before code) = .goes l') ∧ Runs (load_system_descriptor 0#16 false) (fun _ u => (Shows u 0#64 l') ∧ (u.regs .LDTR_valid = false)) (fun _ _ => False) (s.first 0 0 0 0) := by
  obtain ⟨l', g, _⟩ := goes (a := Level.loadLocal 0 (before code)) (fun t => t.rights.ldt = 0) (by decide +kernel)
  exact ⟨l', g, lldt_agrees 0#16 (first_shown s _ _ _ _) (first_clean s _ _ _ _).plain g⟩
/-- `ltr` with 0x28: the byte at 0x82D becomes 0x8B, where 0x89 was -/
theorem both_ltr : ∃ l', (Level.loadTask 0x28 (before code) = .goes l') ∧ ((before code).mem 0x82D = 0x89) ∧ (l'.mem 0x82D = 0x8B) ∧ Runs (load_system_descriptor 0x28#16 true) (fun _ u => Shows u 0#64 l') (fun _ _ => False) (s.first 0 0 0 0) := by
  obtain ⟨l', g, w⟩ := goes (a := Level.loadTask 0x28 (before code)) (fun t => t.mem 0x82D = 0x8B) (by decide +kernel)
  have t : Level.tidy code = true := by decide +kernel
  exact ⟨l', g, by decide +kernel, w, mono (ltr_agrees (first_shown s _ _ _ _) (first_ours s _ _ _ _) (first_zero s _ _ _ _) (by decide) 0x28#16 (fun i p hi h => by
    have h : Level.translate (Level.memory code) 0x6000 (0x828 + i) = some p := h
    rw [Level.low_of t (by omega)] at h; cases h; exact .inl (by show 0x828 + i < 0x6000; omega)) g) (fun _ _ h => h.1) (fun _ _ h => h)⟩
/-- `mov ds, 0x18`, where 0x1B was -/
theorem both_seg : ∃ l', (Level.loadSeg .ds 0x18 (before code) = .goes l') ∧ (l'.segs.ds.sel = 0x18) ∧ Runs (load_data_segment_register (place' .ds) 0x18#16) (fun _ u => Shows u 0#64 l') (fun _ _ => False) (s.first 0 0 0 0) := by
  obtain ⟨l', g, w⟩ := goes (a := Level.loadSeg .ds 0x18 (before code)) (fun t => t.segs.ds.sel = 0x18) (by decide +kernel)
  exact ⟨l', g, w, mono (seg_agrees (first_shown s _ _ _ _) (first_ours s _ _ _ _) (by decide) .ds 0x18#16 g) (fun _ _ h => h.1) (fun _ _ h => h)⟩
/-! ## The three in their order -/
/-- what stays true from the first of the three instructions to the last: the tables `m`, the memory `M`, and the switches that let the model read its next byte of code -/
structure Steady (m : Tables) (M : BitVec 64 → BitVec 8) (w : St) : Prop where
  sit : Sit m w
  mem : w.mem = M
  zero : w.regs .cur_cpl = 0
  root : w.regs .in_vmx_root = false
  lme : BitVec.access (w.regs .EFER) 8 = 1#1
  code : (w.regs .SegCache)[1]!.seg_l = 1#1
/-- the registers that `Steady` looks at, but the cache, cr0 and cr4 -/
def matters (r : Register) : Bool := match r with | .ept_active | .a20_enabled | .in_vmx_non_root | .EFER | .cur_mode | .locked_insn | .CR3 | .has_page1gb | .DR7 | .cur_cpl | .in_vmx_root | .SegCache => true | _ => false
theorem Steady.on {m : Tables} {M : BitVec 64 → BitVec 8} {w u : St} (f : Steady m M w) (e : u.mem = w.mem) (k : ∀ r, matters r = true → u.regs r = w.regs r) (kn : Known m (u.regs .ptc))
    (c0 : BitVec.access (u.regs .CR0) 31 = 1#1) (c4 : (BitVec.access (u.regs .CR4) 12 = 0#1) ∧ (BitVec.access (u.regs .CR4) 17 = 0#1)) : Steady m M u := by
  obtain ⟨⟨t, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1⟩, _, q⟩, mm, z, rt, lm, co⟩ := f
  have g (x : BitVec 64) : u.get x 8 = w.get x 8 := by
    have (n : Nat) : ∀ x, u.get x n = w.get x n := by induction n with | zero => intro x; rfl | succ n ih => intro x; simp only [St.get, ih, e]
    exact this 8 x
  refine ⟨⟨?_, ⟨?_, ?_, ?_, c0, ?_, ?_, c4.1, c4.2, ?_, ?_⟩, kn, ?_⟩, e.trans mm, ?_, ?_, ?_, ?_⟩
  · rw [← t]; simp only [St.tables, g, k .CR3 rfl, k .has_page1gb rfl]
  all_goals rw [k _ rfl]; assumption
/-- the next byte of code, and `Steady` after it -/
theorem Steady.next {m : Tables} {M : BitVec 64 → BitVec 8} {w : St} (f : Steady m M w) (x q : BitVec 64) (b : BitVec 8) (g : Leads m w .PT_Execute x q) (e : w.regs .decode_pos = x) (near : x.toNat = (w.regs .insn_start).toNat + 2) (c : canon x) (hb : M q = b) : Next b (Steady m M) w := by
  refine mono (fetched f.sit x q b g e near c (by rw [f.mem]; exact hb)) (fun _ v h => ⟨h.1, h.2.1, ?_⟩) (fun _ _ h => h)
  obtain ⟨_, k, e, kn, _⟩ := h
  exact f.on e (fun r hr => k r (by rintro rfl; cases hr) (by rintro rfl; cases hr)) kn (by rw [k _ (by decide) (by decide)]; exact f.sit.plain.paging) (by rw [k _ (by decide) (by decide)]; exact ⟨f.sit.plain.four, f.sit.plain.pcid⟩)
theorem Known.fewer {m : Tables} {c c' : List ptc_entry} (k : Known m c) (h : ∀ e ∈ c', e ∈ c) : Known m c' := fun e he => k e (h e he)
/-- what stands between two of them, in the example: rax gets the next number, and the next instruction begins at `i` -/
def toNext (a i : BitVec 64) : SailM Unit := do
  writeReg .GPR (vectorUpdate (← readReg .GPR) 0 a)
  writeReg .insn_start i
  writeReg .decode_pos (i + 2#64)
theorem toNext_keeps (a i : BitVec 64) : Keeps (toNext a i) := by
  intro s c; simp [toNext, bind']
  exact ((c.set .GPR _ rfl).set .insn_start _ rfl).set .decode_pos _ rfl
/-- the machine before: PGE is still on, 0xA4 in cr4 -/
def St.old (s : St) : St := (s.first 0x24 0 0 0x3000).set .CR4 0xA4#64
theorem old_steady : Steady (s.first 0x24 0 0 0x3000).tables (s.first 0x24 0 0 0x3000).mem s.old := by
  have o := first_ours s 0x24 0 0 0x3000
  have a := first_at s 0x24 0 0 0x3000 0xE0 (.inl ⟨rfl, rfl⟩)
  have f : Steady (s.first 0x24 0 0 0x3000).tables (s.first 0x24 0 0 0x3000).mem (s.first 0x24 0 0 0x3000) := ⟨⟨rfl, o.plain, o.known, o.quiet⟩, rfl, a.zero, a.root, a.lme, a.code⟩
  refine f.on rfl (fun r h => other _ _ _ (by rintro rfl; cases h)) ?_ ?_ ?_
  · rw [St.old, other _ _ _ (by decide)]; exact o.known
  · rw [St.old, other _ _ _ (by decide)]; exact o.plain.paging
  · rw [St.old, Runs.same]; decide
theorem leads_any {w : St} (f : Steady (s.first 0x24 0 0 0x3000).tables (s.first 0x24 0 0 0x3000).mem w) (x : BitVec 64) (h3 : place x 3 0x6000#64 = 0x6000#64) (h2 : place x 2 0x7000#64 = 0x7000#64) (hx : (0#64 &&& mask 2) ||| (x &&& ~~~ mask 2) = x) : Leads (s.first 0x24 0 0 0x3000).tables w .PT_Execute x x := by
  obtain ⟨r, d, e, al, dd⟩ := first_leads s 0x24 0 0 0x3000 x h3 h2 hx
  refine ⟨r, d, e, ?_, dd⟩
  rw [← al]; simp only [allowed, f.zero, first_zero]
/-- after `toNext` it stands at the next one -/
theorem toNext_at {w : St} (f : Steady (s.first 0x24 0 0 0x3000).tables (s.first 0x24 0 0 0x3000).mem w) (a i : BitVec 64) (b : BitVec 8) (h : (i = 0x3003#64 ∧ b = 0xC0) ∨ (i = 0x3006#64 ∧ b = 0xD8)) :
    Runs (toNext a i) (fun _ u => At b a (Steady (s.first 0x24 0 0 0x3000).tables (s.first 0x24 0 0 0x3000).mem) u) (fun _ _ => False) w := by
  simp only [toNext, bind', read', write']
  have g := f.on (u := ((w.set .GPR (vectorUpdate (w.regs .GPR) 0 a)).set .insn_start i).set .decode_pos (i + 2#64)) rfl
    (fun r h => by rw [other _ _ _ (by rintro rfl; cases h), other _ _ _ (by rintro rfl; cases h), other _ _ _ (by rintro rfl; cases h)])
    (by rw [other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide)]; exact f.sit.known) (by rw [other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide)]; exact f.sit.plain.paging)
    (by rw [other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide)]; exact ⟨f.sit.plain.four, f.sit.plain.pcid⟩)
  refine ⟨g.zero, by simp [gpr, vectorUpdate], g.root, g.lme, g.code, ?_⟩
  have mem (q : BitVec 64) : (s.first 0x24 0 0 0x3000).mem q = (Level.memory code q.toNat).toBitVec := by unfold St.first; rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact g.next 0x3005#64 0x3005#64 _ (leads_any s g _ (by decide) (by decide) (by decide)) (by rw [Runs.same]; decide) (by rw [other _ _ _ (by decide), Runs.same]; decide) (by decide) (by rw [mem]; decide +kernel)
  · exact g.next 0x3008#64 0x3008#64 _ (leads_any s g _ (by decide) (by decide) (by decide)) (by rw [Runs.same]; decide) (by rw [other _ _ _ (by decide), Runs.same]; decide) (by decide) (by rw [mem]; decide +kernel)
/-- **`first_known` is not empty**: the three instructions, read from memory, run one behind the other from a machine with PGE on, and behind them nothing old is left -/
theorem both_first (bare : Bare pfx) : Runs (do dispatch_2byte_gpr 34 pfx; toNext 0x80010033 0x3003; dispatch_2byte_gpr 34 pfx; toNext 0x7000 0x3006; dispatch_2byte_gpr 34 pfx) (fun _ u => (u.regs .CR3 = 0x7000) ∧ ∀ m, Known m (u.regs .ptc)) (fun _ _ => False) s.old := by
  have f := old_steady s
  have rax : gpr s.old 0 = 0x24 := by rw [gpr, St.old, other _ _ _ (by decide)]; exact (first_at s 0x24 0 0 0x3000 0xE0 (.inl ⟨rfl, rfl⟩)).rax
  have pos : (s.old.regs .decode_pos = 0x3002#64) ∧ (s.old.regs .insn_start = 0x3000#64) := by rw [St.old, other _ _ _ (by decide), other _ _ _ (by decide)]; simp [St.first]
  have mem (q : BitVec 64) : (s.first 0x24 0 0 0x3000).mem q = (Level.memory code q.toNat).toBitVec := by unfold St.first; rfl
  have on {v u : St} (c : Register) (hc : c = .CR0 ∨ c = .CR4) (o : Only c v u) (r : Register) (h : matters r = true) : u.regs r = v.regs r :=
    o.2 r (by cases r <;> first | rfl | cases h) (by rcases hc with rfl | rfl <;> rintro rfl <;> cases h) (by rintro rfl; cases h)
  refine first_known pfx bare.1 bare.2.1 bare.2.2 _ _ (toNext_keeps _ _) (toNext_keeps _ _) 0x7000 (by decide) _ _ f.sit.plain (.inl (by rw [St.old, Runs.same]; decide))
    ⟨f.zero, rax, f.root, f.lme, f.code, f.next 0x3002 0x3002 0xE0 (leads_any s f _ (by decide) (by decide) (by decide)) pos.1 (by rw [pos.2]; decide) (by decide) (by rw [mem]; decide +kernel)⟩
    (fun v u p o e w => toNext_at s (p.on o.1 (on .CR4 (.inr rfl) o) (p.sit.known.fewer w) (by rw [o.2 _ rfl (by decide) (by decide)]; exact p.sit.plain.paging) (by rw [e]; decide)) _ _ _ (.inl ⟨rfl, rfl⟩))
    (fun v u p o e w => mono (toNext_at s (p.on o.1 (on .CR0 (.inl rfl) o) (by rw [w]; exact p.sit.known) (by rw [e]; decide) (by rw [o.2 _ rfl (by decide) (by decide)]; exact ⟨p.sit.plain.four, p.sit.plain.pcid⟩)) _ _ _ (.inr ⟨rfl, rfl⟩))
      (fun _ _ h => ⟨h.zero, h.rax, h.root, h.lme, h.code, mono h.next (fun _ _ h => ⟨h.1, h.2.1, trivial⟩) (fun _ _ h => h)⟩) (fun _ _ h => h))
end Runs
