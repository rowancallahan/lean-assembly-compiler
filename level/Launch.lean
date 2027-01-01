-- SPDX-License-Identifier: GPL-2.0-only
import Ready
/-! # Once, at the start: from "our code gets control" to "the first program runs in ring 3"
**`start_way`**: the whole of `once` in way.S, then `load` and `iretq`. Before our `mov cr3` the memory is seen through the firmware's page tables: what is assumed of them, and of the machine that the firmware leaves, is `Firmware`. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice)
open Proven.Top X86K JT
attribute [local irreducible] rg read8
section
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways}
/-- what our code reads, writes and runs before its `mov cr3`: its own bytes, the page tables, the segments, and the 26 bytes at `x` for `lgdt` and `lidt` -/
def early (p : Box.Places) (w : Gat.Ways) (x a : Nat) : Bool := decide ((w.stubs ≤ a ∧ a < w.stubs + 0x1200) ∨ (p.tables ≤ a ∧ a < p.tables + 16384) ∨ (w.gdt ≤ a ∧ a < w.gdt + 56) ∨ (x ≤ a ∧ a < x + 26))
/-- what is assumed of the registers that the firmware leaves: paging is on; four levels, PCIDE off, SMEP, SMAP and CET off; 64-bit mode; no trap at `mov dr7` -/
structure FirmwareRights (phys : Nat) (r : Rights) : Prop where
  cr0 : bit 31 r.cr0 = true
  cr4 : (bit 12 r.cr4 = false) ∧ (bit 17 r.cr4 = false) ∧ (bits 20 4 r.cr4 = 0)
  efer : (bit 8 r.efer = true) ∧ (bit 10 r.efer = true)
  dr7 : bit 13 r.dr7 = false
  phys : r.phys = phys
/-- **all that is assumed of the firmware** (UEFI, after ExitBootServices): 64-bit mode in ring 0; its page tables lead our addresses to themselves, writable and to be run, and no other address there; and they do not lie where we write, so they stay as they are. NT is 0 -/
structure Firmware (phys : Nat) (W : Nat → Bool) (s : State MachineData) : Prop where
  ring : s.ring = 0
  ident : Ident (translate s.mem s.rights.cr3) W
  apart : ∀ (m : Mem), (∀ (q : Nat), W q = false → m q = s.mem q) → translate m s.rights.cr3 = translate s.mem s.rights.cr3
  nt : bit 14 s.at'.flags = false
  rights : FirmwareRights phys s.rights
/-- the machine on the way: memory `m`, the registers of `Rights`, the distance in our code, rsp, and Kraken's registers but rsp -/
structure Sit (base : Nat) (m : Mem) (r : Rights) (o sp : Nat) (f : Nat → UInt64) (z : MachineData) (t : State MachineData) : Prop where
  mem : t.mem = m
  rights : t.rights = r
  rip : t.at'.rip = base + o
  rsp : t.at'.rsp = sp
  regs : ∀ (k : Nat), k < 16 → k ≠ 4 → rg t.others k = f k
  zmms : t.others.zmms = z.zmms
  ring : t.ring = 0
  off : bit 9 t.at'.flags = false
  nt : bit 14 t.at'.flags = false
/-- where our code can go on: the page tables that count lead `W` to itself, and do not lie in it -/
structure Sees (W : Nat → Bool) (base : Nat) (m : Mem) (cr3 : Nat) : Prop where
  ident : Ident (translate m cr3) W
  apart : ∀ (m' : Mem), (∀ (q : Nat), W q = false → m' q = m q) → translate m' cr3 = translate m cr3
  code : Lies W base m
variable {W : Nat → Bool} {base : Nat} {m : Mem} {r : Rights} {o sp : Nat} {f : Nat → UInt64} {z : MachineData} {t : State MachineData}
abbrev Low (t : State MachineData) : Prop := t.ring = 0
/-- one instruction of Kraken's that changes one register, not rsp -/
theorem Sit.kraken (S : Sit base m r o sp f z t) (E : Sees W base m r.cr3) (sm : (base + o < 2 ^ 64) ∧ (sp < 2 ^ 64)) {g : Nat → UInt64} {o' : Nat} (small : base + o' < 2 ^ 64) {Q : State MachineData → Prop}
    (G : ∀ (c : Choice), ∃ (h : Nat → UInt64), Gives W (ours' base) c (dOf t) o m h o' m ∧ (h 4 = rg (dOf t) 4) ∧ (∀ (k : Nat), k < 16 → k ≠ 4 → h k = g k)) (k : ∀ (u : State MachineData), Sit base m r o' sp g z u → Comes (ours' base) Low u Q) : Comes (ours' base) Low t Q := fun c => by
  obtain ⟨h, ⟨d', g1, g2, g3⟩, h4, hk⟩ := G (c 0)
  have G' : GoesJ W (ours' base) (fun _ _ _ => True) (dOf t) o t.mem fun d' x m' => (x = o') ∧ (m' = m) ∧ (∀ (k : Nat), k < 16 → rg d' k = h k) ∧ (d'.zmms = (dOf t).zmms) := fun c' => by
    obtain ⟨h', ⟨e', f1, f2, f3⟩, h4', hk'⟩ := G (c' 0)
    rw [S.mem]; exact ⟨1, e', o', m, by show (some _).bind _ = _; exact f1, ⟨rfl, rfl, fun k hk2 => by
      by_cases q : k = 4
      · subst q; rw [f2 4 hk2, h4', h4]
      · rw [f2 k hk2, hk' k hk2 q, hk k hk2 q], f3⟩, fun j _ => by
        cases j with
        | zero => exact ⟨_, _, _, rfl, trivial⟩
        | succ j => cases Nat.le_zero.1 (Nat.le_of_succ_le_succ ‹_›); exact ⟨e', o', m, f1, trivial⟩⟩
  refine ((ours_run (o := o) (by rw [S.mem, S.rights]; exact E.ident) (by rw [S.mem, S.rights]; exact E.apart) S.rip sm.1 (by rw [S.rsp]; exact sm.2) G').wide (J' := Low) (fun u ⟨_, _, _, _, L⟩ => by show u.at'.cs % 4 = 0; rw [L.kept.cs]; exact S.ring)
    (fun u h => h)).after (fun u ⟨d', x, m', ⟨q1, q2, q3, q4⟩, L⟩ => k u ?_) c
  subst q1 q2
  exact ⟨funext fun q => by by_cases w : W q = true; exact L.mem q w; exact (L.kept.mem q (by simpa using w)).trans (congrFun S.mem q), L.kept.rights.trans S.rights, by rw [L.rip]; exact Nat.mod_eq_of_lt small, by rw [L.rsp, q3 4 (by decide), h4, dOf_rsp t (by rw [S.rsp]; exact sm.2)]; exact S.rsp,
    fun k h1 h2 => (L.regs k h1 h2).trans ((q3 k h1).trans (hk k h1 h2)), L.zmms.trans (q4.trans S.zmms), by unfold State.ring; rw [L.kept.cs]; exact S.ring, (same_bit (by decide) L.kept.flags).trans S.off, (same_bit (by decide) L.kept.flags).trans S.nt⟩
/-- `mov a, x` -/
theorem Sit.num (S : Sit base m r o sp f z t) (E : Sees W base m r.cr3) (hs : sp < 2 ^ 64) (a : Nat) (x : Int64) {l : List UInt8} (line : wayLines o = some l) (e : ∀ (pc : Int64), decode pc l = some (dW (.mov (.reg (x86R64 a)) (.imm (.int64 x))) l.length)) (ha : (a < 16) ∧ (a ≠ 4)) {Q : State MachineData → Prop}
    (k : ∀ (u : State MachineData), Sit base m r (o + l.length) sp (set f a x.toUInt64) z u → Comes (ours' base) Low u Q) : Comes (ours' base) Low t Q := by
  have en := way_end line; have ro := E.code.room
  refine S.kraken E ⟨by omega, hs⟩ (by omega) (fun c => ⟨_, f_num (E.code.next line) (e _) ha.1, by unfold set; rw [if_neg (Ne.symm ha.2)], fun k h1 h2 => ?_⟩) k
  unfold set; split; rfl; exact (dOf_other t h1 h2).trans (S.regs k h1 h2)
/-- `lea a, [b + x]` -/
theorem Sit.lea (S : Sit base m r o sp f z t) (E : Sees W base m r.cr3) (hs : sp < 2 ^ 64) (a b : Nat) (x : Int64) {l : List UInt8} (line : wayLines o = some l) (e : ∀ (pc : Int64), decode pc l = some (dW (.lea (x86R64 a) (x86Mem b x)) l.length)) (ha : (a < 16) ∧ (a ≠ 4) ∧ (b < 16) ∧ (b ≠ 4)) {Q : State MachineData → Prop}
    (k : ∀ (u : State MachineData), Sit base m r (o + l.length) sp (set f a (f b + x.toUInt64)) z u → Comes (ours' base) Low u Q) : Comes (ours' base) Low t Q := by
  have en := way_end line; have ro := E.code.room
  refine S.kraken E ⟨by omega, hs⟩ (by omega) (fun c => ⟨_, f_lea (E.code.next line) (e _) ha.1, by unfold set; rw [if_neg (Ne.symm ha.2.1)], fun k h1 h2 => ?_⟩) k
  unfold set; split
  · rw [dOf_other t ha.2.2.1 ha.2.2.2, S.regs b ha.2.2.1 ha.2.2.2]
  · exact (dOf_other t h1 h2).trans (S.regs k h1 h2)
/-- an instruction of Level.lean that changes registers of `Rights` -/
theorem Sit.special (S : Sit base m r o sp f z t) (E : Sees W base m r.cr3) {l : List UInt8} {x : Special} (line : wayLines o = some l) (no : ∀ (pc : Int64), decode pc l = none) (e : special l = some x) {r' : Rights} {m' : Mem}
    (a : act t x = some (State.on { t with rights := r', mem := m' } l.length)) {Q : State MachineData → Prop} (k : ∀ (u : State MachineData), Sit base m' r' (o + l.length) sp f z u → Comes (ours' base) Low u Q) : Comes (ours' base) Low t Q := by
  have en := way_end line; have ro := E.code.room
  refine (Comes.one (Q := (· = _)) (fun c => step_special S.rip (by show base + o < _; omega) line S.ring (fun i hi => ?_) no e a c) S.ring S.ring rfl).after fun u hu => k u ?_
  · obtain ⟨g1, g2⟩ := (E.code.next line).there i hi; obtain ⟨q, q1, q2, _, q4⟩ := E.ident.here _ g1; rw [S.rip, S.mem, S.rights]; exact ⟨q, q1, q4, by rw [q2]; exact g2⟩
  · subst hu; exact ⟨rfl, rfl, by show t.at'.rip + _ = _; rw [S.rip, Nat.add_assoc], S.rsp, S.regs, S.zmms, S.ring, S.off, S.nt⟩
/-! ## What the bytes at an address are, if it leads to itself -/
theorem ident_pen (I : Ident (translate t.mem t.rights.cr3) W) {a n : Nat} (h : ∀ (i : Nat), i < n → W (a + i) = true) : t.writable a n = true := by
  unfold State.writable; refine List.all_eq_true.2 fun i hi => ?_; obtain ⟨p, p1, _, p3, _⟩ := I.here _ (h i (List.mem_range.1 hi)); rw [p1]; simpa using p3
theorem ident_there (I : Ident (translate t.mem t.rights.cr3) W) {a n : Nat} (h : ∀ (i : Nat), i < n → W (a + i) = true) : t.there a n = true := by
  unfold State.there; refine List.all_eq_true.2 fun i hi => ?_; obtain ⟨p, p1, _⟩ := I.here _ (h i (List.mem_range.1 hi)); rw [p1]; rfl
theorem ident_read (I : Ident (translate t.mem t.rights.cr3) W) {a : Nat} (h : ∀ (i : Nat), i < 8 → W (a + i) = true) : t.read a = word t.mem a := by
  unfold State.read; refine word_congr fun i hi => ?_; obtain ⟨p, p1, p2, _⟩ := I.here _ (h i hi); rw [p1, ← p2]; rfl
/-! ## What each value gives -/
theorem Sit.right (S : Sit base m r o sp f z t) (E : Sees W base m r.cr3) {l : List UInt8} {x : Special} (line : wayLines o = some l) (no : ∀ (pc : Int64), decode pc l = none) (e : Level.special l = some x) (g : Rights → Rights)
    (a : act t x = some (State.on { t with rights := g t.rights } l.length)) {Q : State MachineData → Prop} (k : ∀ (u : State MachineData), Sit base m (g r) (o + l.length) sp f z u → Comes (ours' base) Low u Q) : Comes (ours' base) Low t Q :=
  S.special E line no e (a.trans (by rw [← S.rights, ← S.mem])) k
theorem act_efer (c : rg t.others 1 = 0xC0000080) (d : rg t.others 2 = 0) (a : rg t.others 0 = 0xD00) (h : (bit 8 t.rights.efer = true) ∧ (bit 10 t.rights.efer = true)) : act t .wrmsr = some (State.on { t with rights := { t.rights with efer := 0xD00 } } 2) := by
  show (writeMsr _ _ t).state.map _ = _; rw [c, d, a, show (0xC0000080 : UInt64).toNat % 2 ^ 32 = 0xC0000080 by decide, show (0 : UInt64).toNat % 2 ^ 32 * 2 ^ 32 + (0xD00 : UInt64).toNat % 2 ^ 32 = 0xD00 by decide]
  unfold writeMsr; rw [if_pos rfl, h.1, h.2, if_neg (by rw [show bit 8 0xD00 = true by decide]; simp), if_neg (by decide)]; rfl
theorem act_sysenter (c : rg t.others 1 = 0x174) (d : rg t.others 2 = 0) (a : rg t.others 0 = 0) : act t .wrmsr = some (State.on { t with rights := { t.rights with sysenter := 0 } } 2) := by
  show (writeMsr _ _ t).state.map _ = _; rw [c, d, a, show (0x174 : UInt64).toNat % 2 ^ 32 = 0x174 by decide, show (0 : UInt64).toNat % 2 ^ 32 * 2 ^ 32 + (0 : UInt64).toNat % 2 ^ 32 = 0 by decide]; rfl
theorem act_cr4 (a : rg t.others 0 = 0x24) (h : bit 12 t.rights.cr4 = false) : act t .cr4 = some (State.on { t with rights := { t.rights with cr4 := 0x24 } } 3) := by
  show (setCr4 _ t).state.map _ = _; rw [a, show (0x24 : UInt64).toNat = 0x24 by decide]; unfold setCr4; rw [h, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; rfl
theorem cr4_all : ∀ x ∈ cr4s, (x < 2 ^ 32) ∧ (bit 5 x = true) ∧ (bit 12 x = false) ∧ (bits 12 6 x = 0) ∧ (bit 19 x = false) ∧ (x < 2 ^ 22) := by decide +kernel
theorem act_guards {x : Nat} (a : (rg t.others 0).toNat = x) (ok : x ∈ cr4s) (h : t.rights.cr4 = 0x24) : act t .cr4 = some (State.on { t with rights := { t.rights with cr4 := x } } 3) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := cr4_all x ok
  show (setCr4 _ t).state.map _ = _; rw [a]; unfold setCr4; rw [h, if_neg (by omega), if_neg (by rw [g2, g3]; decide), if_neg (by rw [g4, g5]; simp; omega)]; rfl
theorem act_cr0 (a : rg t.others 0 = 0x80010033) : act t .cr0 = some (State.on { t with rights := { t.rights with cr0 := 0x80010033 } } 3) := by
  show (setCr0 _ t).state.map _ = _; rw [a, show (0x80010033 : UInt64).toNat = 0x80010033 by decide]; unfold setCr0; rw [if_neg (by decide), if_neg, if_neg (by decide)]; rfl
  rw [show bit 31 0x80010033 = true by decide, show bit 0 0x80010033 = true by decide, show bit 29 0x80010033 = false by decide, show bit 16 0x80010033 = true by decide]; simp
theorem act_cr3 {x : Nat} (a : (rg t.others 0).toNat = x) (h1 : x < 2 ^ t.rights.phys) (h2 : x % 4096 = 0) (h3 : t.rights.cr4 = 0x24) (h4 : t.rights.phys ≤ 52) : act t .cr3 = some (State.on { t with rights := { t.rights with cr3 := x } } 3) := by
  show (setCr3 _ t).state.map _ = _; rw [a]; unfold setCr3; rw [if_neg (by omega), h3, h2, show bit 7 0x24 = false by decide, show bit 17 0x24 = false by decide, if_neg (by simp; omega)]; rfl
theorem act_lldt (a : rg t.others 0 = 0) : act t .lldt = some (State.on { t with rights := { t.rights with ldt := 0 } } 3) := by
  show (loadLocal _ t).state.map _ = _; rw [a, show (0 : UInt64).toNat = 0 by decide]; rfl
theorem act_dr7 (a : rg t.others 0 = 0x400) (h : bit 13 t.rights.dr7 = false) : act t .dr7 = some (State.on { t with rights := { t.rights with dr7 := 0x400 } } 3) := by
  show (setDr7 _ t).state.map _ = _; rw [a, show (0x400 : UInt64).toNat = 0x400 by decide]; unfold setDr7; rw [h, if_neg (by decide), if_neg (by decide)]; rfl
theorem act_table (I : Ident (translate t.mem t.rights.cr3) W) (idt : Bool) {a last at' : Nat} (h : ∀ (i : Nat), i < 10 → W (a + i) = true) (h1 : word t.mem a % 65536 = last) (h2 : word t.mem (a + 2) = at') (h3 : at' < 2 ^ 47) :
    loadTable idt a t = .goes { t with rights := if idt then { t.rights with idt := at', idtLast := last } else { t.rights with gdt := at', gdtLast := last } } := by
  unfold loadTable; dsimp only
  have z : t.read a % 65536 = last := by
    rw [← h1]; unfold State.read; rw [word_eq, word_eq]
    have g := fun i (hi : i < 10) => I.here _ (h i hi)
    have g' : ∀ (i : Nat), i < 10 → ((translate t.mem t.rights.cr3 (a + i)).map fun p => t.mem p.place).getD 0 = t.mem (a + i) := fun i hi => by obtain ⟨p, p1, p2, _⟩ := g i hi; rw [p1, ← p2]; rfl
    have := g' 0 (by decide); rw [Nat.add_zero] at this; rw [this, g' 1 (by decide)]; omega
  rw [z, ident_read I (fun i hi => by rw [Nat.add_assoc]; exact h _ (by omega)), h2, ident_there I h, show canonical at' = true by unfold canonical; rw [decide_eq_true_eq]; omega]; rfl
/-- the line of the task state, as nano's `boxgates` writes it -/
theorem act_task {a T : Nat} (I : Ident (translate t.mem t.rights.cr3) W) (h : ∀ (i : Nat), i < 16 → W (a + i) = true) (ax : rg t.others 0 = 0x28) (g : (t.rights.gdt + 40 = a) ∧ (t.rights.gdtLast = 55)) (hT : T < 2 ^ 47) (d : word t.mem a = 0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) (e : word t.mem (a + 8) = T / 4294967296) :
    ∃ (m' : Mem), (act t .ltr = some (State.on { t with rights := { t.rights with tss := T, tssLast := 103 }, mem := m' } 3)) ∧ (∀ (q : Nat), (q < a ∨ a + 8 ≤ q) → m' q = t.mem q) := by
  have F : Flat t a (bytes (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936 + 2 ^ 41)).length a := fun i hi => by
    rw [show (bytes _).length = 8 by simp [bytes]] at hi; obtain ⟨p, p1, p2, _⟩ := I.here _ (h i (by omega)); rw [p1, ← p2]; rfl
  refine ⟨(t.write a (bytes (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936 + 2 ^ 41))).mem, ?_, fun q hq => (F.write q).trans (if_neg (by rw [show (bytes _).length = 8 by simp [bytes]]; omega))⟩
  have b : baseOf (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) + bits 0 32 (T / 4294967296) * 2 ^ 32 = T := by unfold baseOf bits; omega
  have b1 : bits 40 5 (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) = 9 := by unfold bits; omega
  have b2 : bits 40 5 (T / 4294967296) = 0 := by unfold bits; omega
  have b3 : present (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) = true := by unfold present bit; rw [decide_eq_true_eq]; omega
  have b4 : bit 55 (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) = false := by unfold bit; rw [decide_eq_false_iff_not]; omega
  have b5 : bits 0 16 (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) + bits 48 4 (0x890000000067 + T % 16777216 * 65536 + T / 16777216 % 256 * 72057594037927936) * 2 ^ 16 = 103 := by unfold bits; omega
  have b6 : canonical T = true := by unfold canonical; rw [decide_eq_true_eq]; omega
  show (loadTask _ t).state.map _ = _; rw [ax, show (0x28 : UInt64).toNat = 0x28 by decide]; unfold loadTask; dsimp only
  rw [show 0x28 % 65536 / 8 * 8 = 40 by decide, g.1, g.2, ident_read I (fun i hi => h i (by omega)), ident_read I (fun i hi => by rw [Nat.add_assoc]; exact h _ (by omega)), d, e, b, b1, b2, b3, b4, b5, b6, ident_there I h, ident_pen I (n := 8) (fun i hi => h i (by omega)), if_neg (by decide), if_neg (by decide)]; rfl
/-! ## The whole -/
theorem back4000 : x86Imm32 (.ofNat (4294967296 - 0x4000)) (.ofNat ((4294967296 - 0x4000) / 256)) (.ofNat ((4294967296 - 0x4000) / 65536)) (.ofNat ((4294967296 - 0x4000) / 16777216)) = -0x4000 := by decide +kernel
/-- where things lie: our 0x1200 bytes, the 224 of the stack, the three tables and the 26 bytes at `x` are apart from each other, the page tables from the page of ring 0 -/
structure Placed (p : Box.Places) (w : Gat.Ways) (x : Nat) : Prop where
  room : (w.stubs + 0x1200 ≤ p.boss + 2097152) ∧ (p.boss + 224 ≤ w.stack) ∧ (p.boss + 2097152 ≤ p.tables ∨ p.tables + 16384 ≤ p.boss) ∧ (x + 26 < 2 ^ 63)
  stack : ∀ (q : Nat), w.stack - 224 ≤ q → q < w.stack → (q < w.stubs ∨ w.stubs + 0x1200 ≤ q) ∧ (q < w.gdt ∨ w.gdt + 56 ≤ q) ∧ (q < w.idt ∨ w.idt + 4096 ≤ q) ∧ (q < w.tss ∨ w.tss + 104 ≤ q)
  segments : (w.gdt + 56 ≤ w.stubs ∨ w.stubs + 0x1200 ≤ w.gdt) ∧ (w.tss + 104 ≤ w.gdt ∨ w.gdt + 56 ≤ w.tss) ∧ (w.idt + 4096 ≤ w.gdt ∨ w.gdt + 56 ≤ w.idt)
  pointers : (x + 26 ≤ p.tables ∨ p.tables + 16384 ≤ x) ∧ (x + 26 ≤ w.gdt ∨ w.gdt + 56 ≤ x)
/-- **what lies in memory when our code gets control**: our bytes, what nano's `boxtables` and `boxgates` have made, the two pointers at `x`, and the first program below the end of the stack -/
structure Laid (p : Box.Places) (w : Gat.Ways) (x : Nat) (m : Mem) : Prop where
  code : ∀ (o : Nat) (l : List UInt8), wayLines o = some l → ∀ (i : Nat) (h : i < l.length), m (w.stubs + o + i) = l[i]
  tables : Box.Loaded p m
  gates : Gat.Loaded w m
  gdt : (word m x % 65536 = 55) ∧ (word m (x + 2) = w.gdt)
  idt : (word m (x + 16) % 65536 = 4095) ∧ (word m (x + 16 + 2) = w.idt)
/-- after the marks: memory `m`, and what of it is as it was -/
structure Marked (p : Box.Places) (w : Gat.Ways) (m0 m : Mem) : Prop where
  tables : Tables p m
  gates : Gates w m
  same : ∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 40 ≤ q) → m q = m0 q
/-- the registers that count from here on -/
def Kept3 (p : Box.Places) (w : Gat.Ways) (x c4 : Nat) (g : Nat → UInt64) : Prop := ((g 7).toNat = p.tables + 16384) ∧ ((g 3).toNat = x) ∧ ((g 13).toNat = w.stack - 176) ∧ ((g 14).toNat = c4)
/-- `cli` and the marks -/
theorem first_part (F : Fits phys p w) {x : Nat} (P : Placed p w x) {s : State MachineData} (Fw : Firmware phys (early p w x) s) (L : Laid p w x s.mem) (ip : s.at'.rip = w.stubs + 0x108F)
    (di : (rg s.others 7).toNat = p.tables) (si : (rg s.others 6).toNat = w.gdt) (bx : (rg s.others 3).toNat = x) (r13 : (rg s.others 13).toNat = w.stack - 176) (hsp : s.at'.rsp < 2 ^ 64) :
    Comes (ours' w.stubs) Low s fun t => ∃ (m : Mem) (g : Nat → UInt64), (Sit w.stubs m s.rights 0x1123 s.at'.rsp g s.others t) ∧ (Marked p w s.mem m) ∧ (Sees (early p w x) w.stubs m s.rights.cr3) ∧ (Kept3 p w x (rg s.others 14).toNat g) := by
  obtain ⟨p1, p2, p3, p4⟩ := P.room; have lo := F.places.low; have al := F.places.aligned.1; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; have ph := F.phys; have ps := P.segments; have pp := P.pointers; have sk := F.stack; have lt := lo.1; have lb := lo.2.1
  have W1 : ∀ (a : Nat), ((w.stubs ≤ a ∧ a < w.stubs + 0x1200) ∨ (p.tables ≤ a ∧ a < p.tables + 16384) ∨ (w.gdt ≤ a ∧ a < w.gdt + 56) ∨ (x ≤ a ∧ a < x + 26)) → early p w x a = true := fun a h => decide_eq_true h
  have A0 : Lies (early p w x) w.stubs s.mem := ⟨by omega, fun o l h i hi => ⟨W1 _ (.inl (by have := way_end h; omega)), L.code o l h i hi⟩⟩
  have E0 : Sees (early p w x) w.stubs s.mem s.rights.cr3 := ⟨Fw.ident, Fw.apart, A0⟩
  -- cli
  refine (Comes.one (Q := (· = (cli s).on 1)) (fun c => step_special ip (by show w.stubs + 0x108F < _; omega) (show wayLines 0x108F = some [0xFA] by decide +kernel) Fw.ring (fun i hi => ?_) (fun _ => rfl) rfl rfl c) Fw.ring Fw.ring rfl).after fun _ e => e ▸ ?_
  · obtain ⟨g1, g2⟩ := (A0.next (show wayLines 0x108F = some [0xFA] by decide +kernel)).there i hi; obtain ⟨q, q1, q2, _, q4⟩ := Fw.ident.here _ g1; rw [ip]; exact ⟨q, q1, q4, by rw [q2]; exact g2⟩
  have S0 : Sit w.stubs s.mem s.rights 0x1090 s.at'.rsp (rg s.others) s.others ((cli s).on 1) := ⟨rfl, rfl, by show s.at'.rip + 1 = _; rw [ip], rfl, fun _ _ _ => rfl, rfl, Fw.ring,
    by show bit 9 (s.at'.flags &&& 0x3FFDFF) = false; unfold bit; rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_and, show Nat.testBit 0x3FFDFF 9 = false by decide, Bool.and_false],
    by show bit 14 (s.at'.flags &&& 0x3FFDFF) = false; have := Fw.nt; unfold bit at this ⊢; rw [← Nat.testBit_eq_decide_div_mod_eq] at this ⊢; rw [Nat.testBit_and, this, Bool.false_and]⟩
  generalize (cli s).on 1 = t0 at S0 ⊢
  -- the marks
  have MF := marks_tables (d := dOf t0) A0 F L.tables L.gates (by rw [dOf_other t0 (by decide) (by decide), S0.regs 7 (by decide) (by decide)]; exact di) (by rw [dOf_other t0 (by decide) (by decide), S0.regs 6 (by decide) (by decide)]; exact si)
    (fun q h1 h2 => W1 q (by omega)) (fun q h1 h2 => W1 q (by omega)) (by omega) (by omega) (by omega) (by omega)
  refine ((ours_run (W := early p w x) (o := 0x1090) (t := t0) (by rw [S0.mem, S0.rights]; exact Fw.ident) (by rw [S0.mem, S0.rights]; exact Fw.apart) S0.rip (by omega) (by rw [S0.rsp]; exact hsp) (J := fun _ _ _ => True) (Q := fun d' o' m' => (o' = 0x1123) ∧ (Tables p m') ∧ (Gates w m') ∧ (∀ (k : Nat), k < 16 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 7 → k ≠ 8 → rg d' k = rg (dOf t0) k) ∧ ((rg d' 7).toNat = p.tables + 16384) ∧ (d'.zmms = (dOf t0).zmms) ∧
      (∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 40 ≤ q) → m' q = s.mem q)) (by rw [S0.mem]; exact MF)).wide (J' := Low) (fun u ⟨_, _, _, _, K⟩ => by show u.at'.cs % 4 = 0; rw [K.kept.cs]; exact S0.ring) (fun u h => h)).after fun t1 ⟨d1, o1, m1, ⟨q1, T1, G1, q4, q5, q6, q7⟩, K⟩ => ?_
  have far : ∀ (q : Nat), early p w x q = false → m1 q = s.mem q := fun q h => by
    have h' : ¬ ((w.stubs ≤ q ∧ q < w.stubs + 0x1200) ∨ (p.tables ≤ q ∧ q < p.tables + 16384) ∨ (w.gdt ≤ q ∧ q < w.gdt + 56) ∨ (x ≤ q ∧ q < x + 26)) := of_decide_eq_false h
    exact q7 q (by omega) (by omega)
  have mem1 : t1.mem = m1 := funext fun q => by
    by_cases h : early p w x q = true
    · exact K.mem q h
    · exact (K.kept.mem q (by simpa using h)).trans ((congrFun S0.mem q).trans (far q (by simpa using h)).symm)
  have E1 : Sees (early p w x) w.stubs m1 s.rights.cr3 := ⟨by rw [Fw.apart m1 far]; exact Fw.ident, fun m' h => (Fw.apart m' fun q hq => (h q hq).trans (far q hq)).trans (Fw.apart m1 far).symm, A0.keep fun q h1 h2 => q7 q (by omega) (by omega)⟩
  have S1 : Sit w.stubs m1 s.rights 0x1123 s.at'.rsp (rg t1.others) s.others t1 := ⟨mem1, K.kept.rights.trans S0.rights, by rw [K.rip, q1]; omega, by rw [K.rsp, q4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), dOf_rsp t0 (by rw [S0.rsp]; exact hsp)]; exact S0.rsp, fun _ _ _ => rfl, K.zmms.trans (q6.trans S0.zmms),
    by unfold State.ring; rw [K.kept.cs]; exact S0.ring, (same_bit (by decide) K.kept.flags).trans S0.off, (same_bit (by decide) K.kept.flags).trans S0.nt⟩
  have k7 : (rg t1.others 7).toNat = p.tables + 16384 := (K.regs 7 (by decide) (by decide)).symm ▸ q5
  have old : ∀ (k : Nat), k < 16 → k ≠ 4 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 7 → k ≠ 8 → rg t1.others k = rg s.others k := fun k h1 h2 h3 h4 h5 h6 h7 => (K.regs k h1 h2).trans ((q4 k h1 h3 h4 h5 h6 h7).trans ((dOf_other t0 h1 h2).trans (S0.regs k h1 h2)))
  have k3 : (rg t1.others 3).toNat = x := by rw [old 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact bx
  have k13 : (rg t1.others 13).toNat = w.stack - 176 := by rw [old 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r13
  exact .here S1.ring ⟨m1, _, S1, ⟨T1, G1, q7⟩, E1, k7, k3, k13, congrArg UInt64.toNat (old 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩
/-- the registers of `Rights` when our page tables count -/
def once3 (p : Box.Places) (w : Gat.Ways) (r : Rights) : Rights := ⟨0x80010033, p.tables, 0x24, 0xD00, 0, w.gdt, 55, w.idt, 4095, r.tss, r.tssLast, r.ldt, r.dr7, r.phys⟩
set_option maxHeartbeats 2000000
/-- `lgdt` to `mov cr3` -/
theorem second_part (F : Fits phys p w) {x : Nat} (P : Placed p w x) {m0 m1 : Mem} (L : Laid p w x m0) (M : Marked p w m0 m1) {r : Rights} (h : FirmwareRights phys r) {sp : Nat} (hsp : sp < 2 ^ 64) {g : Nat → UInt64} (E : Sees (early p w x) w.stubs m1 r.cr3) {c4 : Nat} (k : Kept3 p w x c4 g) {z : MachineData} {t1 : State MachineData} (S1 : Sit w.stubs m1 r 0x1123 sp g z t1) :
    Comes (ours' w.stubs) Low t1 fun t => ∃ (g' : Nat → UInt64), (Sit w.stubs m1 (once3 p w r) 0x1184 sp g' z t) ∧ (g' 13 = g 13) ∧ (g' 14 = g 14) := by
  obtain ⟨p1, p2, p3, p4⟩ := P.room; have lo := F.places.low; have al := F.places.aligned.1; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; have ph := F.phys; have ps := P.segments; have pp := P.pointers; have sk := F.stack; have lt := lo.1; have lb := lo.2.1
  have W1 : ∀ (a : Nat), ((w.stubs ≤ a ∧ a < w.stubs + 0x1200) ∨ (p.tables ≤ a ∧ a < p.tables + 16384) ∨ (w.gdt ≤ a ∧ a < w.gdt + 56) ∨ (x ≤ a ∧ a < x + 26)) → early p w x a = true := fun a h => decide_eq_true h
  have wm : ∀ (a : Nat), (a + 8 ≤ p.tables ∨ p.tables + 16384 ≤ a) → (a + 8 ≤ w.gdt + 8 ∨ w.gdt + 40 ≤ a) → word m1 a = word m0 a := fun a h1 h2 => word_congr fun i hi => M.same _ (by omega) (by omega)
  -- the two tables
  refine S1.right E (show wayLines 0x1123 = some [0x0F, 0x01, 0x13] by decide +kernel) (fun _ => rfl) (x := .lgdt) rfl (fun r => { r with gdt := w.gdt, gdtLast := 55 }) (by
    show (loadTable false (rg t1.others 3).toNat t1).state.map _ = _
    rw [act_table (W := early p w x) (by rw [S1.mem, S1.rights]; exact E.ident) false (last := 55) (at' := w.gdt) (fun i hi => W1 _ (by rw [S1.regs 3 (by decide) (by decide), k.2.1]; omega)) (by rw [S1.regs 3 (by decide) (by decide), k.2.1, S1.mem, wm _ (by omega) (by omega)]; exact L.gdt.1) (by rw [S1.regs 3 (by decide) (by decide), k.2.1, S1.mem, wm _ (by omega) (by omega)]; exact L.gdt.2) (by omega)]; rfl) fun t2 S2 => ?_
  refine S2.right E (show wayLines 0x1126 = some [0x0F, 0x01, 0x5B, 0x10] by decide +kernel) (fun _ => rfl) (x := .lidt) rfl (fun r => { r with idt := w.idt, idtLast := 4095 }) (by
    show (loadTable true ((rg t2.others 3).toNat + 16) t2).state.map _ = _
    rw [act_table (W := early p w x) (by rw [S2.mem, S2.rights]; exact E.ident) true (last := 4095) (at' := w.idt) (fun i hi => W1 _ (by rw [S2.regs 3 (by decide) (by decide), k.2.1]; omega)) (by rw [S2.regs 3 (by decide) (by decide), k.2.1, S2.mem, wm _ (by omega) (by omega)]; exact L.idt.1) (by rw [S2.regs 3 (by decide) (by decide), k.2.1, S2.mem, wm _ (by omega) (by omega)]; exact L.idt.2) (by omega)]; rfl) fun t3 S3 => ?_
  -- EFER, sysenter
  refine S3.num E hsp 1 (0xC0000080) (show wayLines 0x112A = some ([0x48, 0xB9] ++ le8 0xC0000080) by decide +kernel) (fun _ => rfl) (by decide) fun t4 S4 => ?_
  refine S4.num E hsp 0 (0xD00) (show wayLines 0x1134 = some ([0x48, 0xB8] ++ le8 0xD00) by decide +kernel) (fun _ => rfl) (by decide) fun t5 S5 => ?_
  refine S5.num E hsp 2 (0) (show wayLines 0x113E = some ([0x48, 0xBA] ++ le8 0) by decide +kernel) (fun _ => rfl) (by decide) fun t6 S6 => ?_
  refine S6.right E (show wayLines 0x1148 = some [0x0F, 0x30] by decide +kernel) (fun _ => rfl) (x := .wrmsr) rfl (fun r => { r with efer := 0xD00 }) (act_efer (by rw [S6.regs 1 (by decide) (by decide)]; rfl) (by rw [S6.regs 2 (by decide) (by decide)]; rfl) (by rw [S6.regs 0 (by decide) (by decide)]; rfl) (by rw [S6.rights]; exact h.efer)) fun t7 S7 => ?_
  refine S7.num E hsp 1 (0x174) (show wayLines 0x114A = some ([0x48, 0xB9] ++ le8 0x174) by decide +kernel) (fun _ => rfl) (by decide) fun t8 S8 => ?_
  refine S8.num E hsp 0 (0) (show wayLines 0x1154 = some ([0x48, 0xB8] ++ le8 0) by decide +kernel) (fun _ => rfl) (by decide) fun t9 S9 => ?_
  refine S9.right E (show wayLines 0x115E = some [0x0F, 0x30] by decide +kernel) (fun _ => rfl) (x := .wrmsr) rfl (fun r => { r with sysenter := 0 }) (act_sysenter (by rw [S9.regs 1 (by decide) (by decide)]; rfl) (by rw [S9.regs 2 (by decide) (by decide)]; rfl) (by rw [S9.regs 0 (by decide) (by decide)]; rfl)) fun t10 S10 => ?_
  -- cr4, cr0, cr3
  refine S10.num E hsp 0 (0x24) (show wayLines 0x1160 = some ([0x48, 0xB8] ++ le8 0x24) by decide +kernel) (fun _ => rfl) (by decide) fun t11 S11 => ?_
  refine S11.right E (show wayLines 0x116A = some [0x0F, 0x22, 0xE0] by decide +kernel) (fun _ => rfl) (x := .cr4) rfl (fun r => { r with cr4 := 0x24 }) (act_cr4 (by rw [S11.regs 0 (by decide) (by decide)]; rfl) (by rw [S11.rights]; exact h.cr4.1)) fun t12 S12 => ?_
  refine S12.num E hsp 0 (0x80010033) (show wayLines 0x116D = some ([0x48, 0xB8] ++ le8 0x80010033) by decide +kernel) (fun _ => rfl) (by decide) fun t13 S13 => ?_
  refine S13.right E (show wayLines 0x1177 = some [0x0F, 0x22, 0xC0] by decide +kernel) (fun _ => rfl) (x := .cr0) rfl (fun r => { r with cr0 := 0x80010033 }) (act_cr0 (by rw [S13.regs 0 (by decide) (by decide)]; rfl)) fun t14 S14 => ?_
  refine S14.lea E hsp 0 7 (-0x4000) (show wayLines 0x117A = some ([0x48, 0x8D, 0x87] ++ le4 (4294967296 - 0x4000)) by decide +kernel) (fun _ => (by rw [← back4000]; rfl)) (by decide) fun t15 S15 => ?_
  have c3 : (rg t15.others 0).toNat = p.tables := by
    rw [S15.regs 0 (by decide) (by decide)]; show (g 7 + (-0x4000 : Int64).toUInt64).toNat = _
    rw [UInt64.toNat_add, k.1, show ((-0x4000 : Int64).toUInt64).toNat = 2 ^ 64 - 16384 by decide]; omega
  refine S15.right E (show wayLines 0x1181 = some [0x0F, 0x22, 0xD8] by decide +kernel) (fun _ => rfl) (x := .cr3) rfl (fun r => { r with cr3 := p.tables }) (act_cr3 c3 (by rw [S15.rights]; show p.tables < 2 ^ r.phys; rw [h.phys]; omega) al (by rw [S15.rights]) (by rw [S15.rights]; show r.phys ≤ 52; rw [h.phys]; exact ph.1)) fun t16 S16 => ?_
  exact .here S16.ring ⟨_, S16, rfl, rfl⟩
/-- and when all is done -/
def once4 (p : Box.Places) (w : Gat.Ways) (phys c4 : Nat) : Rights := ⟨0x80010033, p.tables, c4, 0xD00, 0, w.gdt, 55, w.idt, 4095, w.tss, 103, 0, 0x400, phys⟩
theorem back381i : x86Imm32 (.ofNat (4294967296 - 0x181)) (.ofNat ((4294967296 - 0x181) / 256)) (.ofNat ((4294967296 - 0x181) / 65536)) (.ofNat ((4294967296 - 0x181) / 16777216)) = -0x181 := by decide +kernel
theorem dec_jmp381 (pc : Int64) : decode pc (0xE9 :: le4 (4294967296 - 0x181)) = some (dW (.jmp (.rel (.int64 (-0x181)))) 5) := by rw [← back381i]; rfl
theorem back381 (base : Nat) : Int64.ofNat ((ours' base).base + (0x11BC + 5)) + -0x181 = Int64.ofNat ((ours' base).base + 0x1040) := by
  show Int64.ofNat (base + (0x11BC + 5)) + -0x181 = Int64.ofNat (base + 0x1040)
  rw [show base + (0x11BC + 5) = base + 0x1040 + 0x181 by omega, Int64.ofNat_add, show Int64.ofNat 0x181 = 0x181 from rfl, Int64.add_assoc, show (0x181 : Int64) + -0x181 = 0 by decide, Int64.add_zero]
/-- the second `mov cr4` to the `jmp` to `load` -/
theorem third_part (F : Fits phys p w) {x : Nat} (P : Placed p w x) {m0 m1 : Mem} (code : ∀ (o : Nat) (l : List UInt8), wayLines o = some l → ∀ (i : Nat) (h : i < l.length), m0 (w.stubs + o + i) = l[i]) (lg : Gat.Loaded w m0) (M : Marked p w m0 m1) {r : Rights} (h : bit 13 r.dr7 = false) (hp : r.phys = phys) {sp : Nat} (hsp : sp < 2 ^ 64) {g : Nat → UInt64} {z : MachineData} {t14 : State MachineData} (S14 : Sit w.stubs m1 (once3 p w r) 0x1184 sp g z t14) {c4 : Nat} (k4 : (g 14).toNat = c4) (ok4 : c4 ∈ cr4s) :
    Comes (ours' w.stubs) Low t14 fun t => ∃ (m2 : Mem) (g' : Nat → UInt64), (Sit w.stubs m2 (once4 p w phys c4) 0x1040 sp g' z t) ∧ (Tables p m2) ∧ (Gates w m2) ∧ (∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 48 ≤ q) → m2 q = m0 q) ∧ (g' 7 = g 13) := by
  subst hp
  obtain ⟨p1, p2, p3, p4⟩ := P.room; have lo := F.places.low; have al := F.places.aligned.1; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; have ps := P.segments; have pp := P.pointers; have sk := F.stack; have lt := lo.1; have lb := lo.2.1
  have wm : ∀ (a : Nat), (a + 8 ≤ p.tables ∨ p.tables + 16384 ≤ a) → (a + 8 ≤ w.gdt + 8 ∨ w.gdt + 40 ≤ a) → word m1 a = word m0 a := fun a h1 h2 => word_congr fun i hi => M.same _ (by omega) (by omega)
  have sees : ∀ {m : Mem} {W : Nat → Bool}, Tables p m → (∀ (a : Nat), W a = true → (p.boss ≤ a) ∧ (a < p.boss + 2097152)) → Lies W w.stubs m → Sees W w.stubs m p.tables := fun {m W} T hW A => ⟨tool_ident F T hW, fun m' h => funext fun a => (translate_closed (tables_closed F T) (fun q h1 h2 => h q (by
    cases z : W q with | false => rfl | true => have := hW q z; omega)) a).1, A⟩
  let B : Nat → Bool := fun a => decide (p.boss ≤ a ∧ a < p.boss + 2097152)
  have hB : ∀ (a : Nat), B a = true → (p.boss ≤ a) ∧ (a < p.boss + 2097152) := fun a h => of_decide_eq_true h
  have LB : ∀ {m : Mem}, (∀ (q : Nat), w.stubs ≤ q → q < w.stubs + 0x1200 → m q = m0 q) → Lies B w.stubs m := fun h => ⟨by omega, fun o l e i hi => ⟨decide_eq_true (by have := way_end e; omega), by have := way_end e; rw [h _ (by omega) (by omega)]; exact code o l e i hi⟩⟩
  have E2 : Sees B w.stubs m1 p.tables := sees M.tables hB (LB fun q h1 h2 => M.same q (by omega) (by omega))
  -- cr4 as it stays
  refine S14.lea E2 hsp 0 14 (0) (show wayLines 0x1184 = some ([0x49, 0x8D, 0x86] ++ le4 0) by decide +kernel) (fun _ => rfl) (by decide) fun t15 S15 => ?_
  refine S15.right E2 (show wayLines 0x118B = some [0x0F, 0x22, 0xE0] by decide +kernel) (fun _ => rfl) (x := .cr4) rfl (fun r => { r with cr4 := c4 }) (act_guards (by rw [S15.regs 0 (by decide) (by decide)]; show (g 14 + (0 : Int64).toUInt64).toNat = c4; rw [show (0 : Int64).toUInt64 = 0 from rfl, UInt64.add_zero]; exact k4) ok4 (by rw [S15.rights]; rfl)) fun t16 S16 => ?_
  -- the task state
  refine S16.num E2 hsp 0 (0x28) (show wayLines 0x118E = some ([0x48, 0xB8] ++ le8 0x28) by decide +kernel) (fun _ => rfl) (by decide) fun t17 S17 => ?_
  obtain ⟨m2, a2, far2⟩ := act_task (t := t17) (W := B) (a := w.gdt + 40) (T := w.tss) (by rw [S17.mem, S17.rights]; exact E2.ident) (fun i hi => decide_eq_true (by omega)) (by rw [S17.regs 0 (by decide) (by decide)]; rfl) (by rw [S17.rights]; exact ⟨rfl, rfl⟩) (by omega)
    (by rw [S17.mem, wm _ (by omega) (by omega)]; exact Gat.seg_word F.small.2 lg 5 (by decide)) (by rw [S17.mem, wm _ (by omega) (by omega)]; exact Gat.seg_word F.small.2 lg 6 (by decide))
  rw [S17.mem] at far2
  have T2 : Tables p m2 := by obtain ⟨m', h1, h2⟩ := M.tables; exact ⟨m', h1, fun i hi => (word_congr fun j hj => far2 _ (by omega)).trans (h2 i hi)⟩
  have G2 : Gates w m2 := by
    obtain ⟨m', h1, h2, h3, h4⟩ := M.gates
    exact ⟨m', h1, fun i g1 g2 => (word_congr fun j hj => far2 _ (by omega)).trans (h2 i g1 g2), fun k hk => (far2 _ (by omega)).trans (h3 k hk), fun k hk => (far2 _ (by omega)).trans (h4 k hk)⟩
  have M2 : ∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 48 ≤ q) → m2 q = m0 q := fun q h1 h2 => (far2 q (by omega)).trans (M.same q h1 (by omega))
  have E3 : Sees B w.stubs m2 p.tables := sees T2 hB (LB fun q h1 h2 => M2 q (by omega) (by omega))
  refine S17.special E2 (show wayLines 0x1198 = some [0x0F, 0x00, 0xD8] by decide +kernel) (fun _ => rfl) (x := .ltr) rfl a2 fun t18 S18 => ?_
  rw [S17.rights] at S18
  -- ldt, dr7
  refine S18.num E3 hsp 0 (0) (show wayLines 0x119B = some ([0x48, 0xB8] ++ le8 0) by decide +kernel) (fun _ => rfl) (by decide) fun t19 S19 => ?_
  refine S19.right E3 (show wayLines 0x11A5 = some [0x0F, 0x00, 0xD0] by decide +kernel) (fun _ => rfl) (x := .lldt) rfl (fun r => { r with ldt := 0 }) (act_lldt (by rw [S19.regs 0 (by decide) (by decide)]; rfl)) fun t20 S20 => ?_
  refine S20.num E3 hsp 0 (0x400) (show wayLines 0x11A8 = some ([0x48, 0xB8] ++ le8 0x400) by decide +kernel) (fun _ => rfl) (by decide) fun t21 S21 => ?_
  refine S21.right E3 (show wayLines 0x11B2 = some [0x0F, 0x23, 0xF8] by decide +kernel) (fun _ => rfl) (x := .dr7) rfl (fun r => { r with dr7 := 0x400 }) (act_dr7 (by rw [S21.regs 0 (by decide) (by decide)]; rfl) (by rw [S21.rights]; exact h)) fun t22 S22 => ?_
  -- on to `load`
  refine S22.lea E3 hsp 7 13 (0) (show wayLines 0x11B5 = some ([0x49, 0x8D, 0xBD] ++ le4 0) by decide +kernel) (fun _ => rfl) (by decide) fun t23 S23 => ?_
  have jm : wayLines 0x11BC = some (0xE9 :: le4 (4294967296 - 0x181)) := by decide +kernel
  refine S23.kraken E3 ⟨by show w.stubs + 0x11BC < _; omega, hsp⟩ (o' := 0x1040) (by omega) (fun c => ⟨_, f_jmp (o' := 0x1040) (E3.code.next jm) (dec_jmp381 _) (back381 _), rfl, fun k h1 h2 => (dOf_other t23 h1 h2).trans (S23.regs k h1 h2)⟩) fun t24 S24 => ?_
  exact .here S24.ring ⟨m2, _, S24, T2, G2, M2, by show (g 13 + (0 : Int64).toUInt64) = g 13; exact UInt64.add_zero _⟩
/-- **from "our code gets control" to "the first program runs in ring 3"**: all 28 instructions of `once` and the marks, then `load`, then `iretq` (state `v`). The program has the registers that lay on the stack; and `v` is a state from which `up_way`, `round_trip` and `stop_outside` go on (`Good`, `Ready`) -/
theorem start_way (F : Fits phys p w) {x : Nat} (P : Placed p w x) {s : State MachineData} (Fw : Firmware phys (early p w x) s) (L : Laid p w x s.mem) (ip : s.at'.rip = w.stubs + 0x108F)
    (di : (rg s.others 7).toNat = p.tables) (si : (rg s.others 6).toNat = w.gdt) (bx : (rg s.others 3).toNat = x) (r13 : (rg s.others 13).toNat = w.stack - 176) (r14 : (rg s.others 14).toNat ∈ cr4s) (sp : (w.stack - 176 ≤ s.at'.rsp) ∧ (s.at'.rsp ≤ w.stack - 40) ∧ ((w.stack - 40 - s.at'.rsp) % 8 = 0))
    {f : Frame} {regs : Nat → UInt64} {n : Nat} {code : Option Nat} (St : Stopped w.stack s.mem f regs n code) (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) :
    Comes (ours' w.stubs) Low s fun u => ∃ (v : State MachineData), (∀ (c : Choice), step (ours' w.stubs) c u = some v) ∧ (v.at' = f) ∧ (v.ring = 3) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regs i) ∧ (v.segs = ⟨data3, data3, data3, data3⟩) ∧ (v.others.zmms = s.others.zmms) ∧
      (Good (ours phys p w) v) ∧ (Ready (small w) (ours phys p w) v) ∧ (∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 48 ≤ q) → v.mem q = s.mem q) ∧ (Tables p v.mem) ∧ (Gates w v.mem) ∧ (v.rights = once4 p w phys (rg s.others 14).toNat) := by
  obtain ⟨p1, p2, p3, p4⟩ := P.room; have lo := F.places.low; have al := F.places.aligned.1; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; have ph := F.phys; have ps := P.segments; have pp := P.pointers; have sk := F.stack; have lt := lo.1; have lb := lo.2.1
  have hsp : s.at'.rsp < 2 ^ 64 := by omega
  refine (first_part F P Fw L ip di si bx r13 hsp).after fun t1 ⟨m1, g1, S1, M1, E1, k1⟩ => (second_part F P L M1 Fw.rights hsp E1 k1 S1).after fun t2 ⟨g2, S2, k2, k4⟩ => (third_part F P L.code L.gates M1 Fw.rights.dr7 Fw.rights.phys hsp S2 (by rw [k4]; exact k1.2.2.2) r14).after fun t ⟨m, g, S3, T, G, same, k3⟩ => ?_
  have ap : ∀ (q : Nat), w.stack - 224 ≤ q → q < w.stack → m q = s.mem q := fun q h1 h2 => same q (by omega) (by have := P.stack q h1 h2; omega)
  obtain ⟨Go, Re⟩ := tool_ready F (s := t) (by rw [S3.mem]; exact T) (by rw [S3.mem]; exact G) (by rw [S3.rights]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r14, rfl, rfl, rfl, rfl, rfl⟩) (fun o l e i hi => by have := way_end e; rw [S3.mem, same _ (by omega) (by omega)]; exact L.code o l e i hi) ⟨p1, p2, p3⟩ P.stack
  have M : Moment (small w) (ours phys p w) t := ⟨Go, Re, S3.ring, S3.off, S3.nt, by rw [S3.rsp]; exact sp.1, by rw [S3.rsp]; exact sp.2.1, by rw [S3.rsp]; exact sp.2.2⟩
  have wd : ∀ (k : Nat), 8 ≤ k → k ≤ 176 → word t.mem (w.stack - k) = word s.mem (w.stack - k) := fun k h1 h2 => by rw [S3.mem]; exact word_congr fun j hj => ap _ (by omega) (by omega)
  have St' : Stopped w.stack t.mem f regs n code := ⟨(wd _ (by decide) (by decide)).trans St.ss, (wd _ (by decide) (by decide)).trans St.rsp, (wd _ (by decide) (by decide)).trans St.flags, (wd _ (by decide) (by decide)).trans St.cs, (wd _ (by decide) (by decide)).trans St.rip, (wd _ (by decide) (by decide)).trans St.code, (wd _ (by decide) (by decide)).trans St.number,
    fun i hi => by rw [S3.mem]; exact (read_congr fun j hj => ap _ (by omega) (by omega)).trans (St.regs i hi)⟩
  refine (down_way (o := ours phys p w) M S3.rip (by rw [S3.regs 7 (by decide) (by decide), k3, k2]; exact k1.2.2.1) St' hc hs hp hf).wide (fun _ h => h.ring) fun u ⟨_, v, h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  have K := M.keep (t := v) h6 fun q _ => congrFun h7 q
  exact ⟨v, h1, h2, by show v.at'.cs % 4 = 3; rw [h2, hc], h3, h5, h4.trans S3.zmms, K.1, K.2, fun q g1 g2 => by rw [h7, S3.mem]; exact same q g1 g2, by rw [h7, S3.mem]; exact T, by rw [h7, S3.mem]; exact G, h6.trans S3.rights⟩
end
end Level
