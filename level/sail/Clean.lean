-- SPDX-License-Identifier: GPL-2.0-only
import Start
import Write
/-! # As long as PGE is off, no walk through any page tables makes a global entry -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
/-- PGE is off and no usable entry is global -/
structure Clean (s : St) : Prop where
  plain : Plain s
  pge : BitVec.access (s.regs .CR4) 7 = 0#1
  none : NoGlobal (s.regs .ptc)
variable {s : St}
/-- writing it cannot spoil `Clean` -/
def calm (r : Register) : Bool := match r with | .ept_active | .a20_enabled | .in_vmx_non_root | .CR0 | .CR4 | .EFER | .cur_mode | .locked_insn | .ptc => false | _ => true
theorem Clean.set (c : Clean s) (r : Register) (x : RegisterType r) (h : calm r = true) : Clean (s.set r x) := by
  have n (q : Register) (hq : calm q = false) : (s.set r x).regs q = s.regs q := other _ _ _ (by rintro rfl; rw [h] at hq; cases hq)
  obtain ⟨⟨a, b, c, d, e, f, g, i, j, k⟩, l, m⟩ := c
  constructor
  · constructor <;> rw [n _ rfl] <;> assumption
  · rw [n _ rfl]; exact l
  · rw [n _ rfl]; exact m
theorem Clean.cache (c : Clean s) (q : List ptc_entry) (h : NoGlobal q) : Clean (s.set .ptc q) := ⟨c.plain.ptc q, by simpa using c.pge, by simpa using h⟩
theorem Clean.put (c : Clean s) (a : BitVec 64) (n : Nat) (x : BitVec (8 * n)) : Clean (s.put a n x) := ⟨⟨c.1.1, c.1.2, c.1.3, c.1.4, c.1.5, c.1.6, c.1.7, c.1.8, c.1.9, c.1.10⟩, c.2, c.3⟩
/-- whatever `m` does, and whether it ends well or with a fault: afterwards the machine is clean again -/
def Keeps {α : Type} (m : SailM α) : Prop := ∀ s, Clean s → Runs m (fun _ u => Clean u) (fun _ u => Clean u) s
theorem keeps_bind {α β : Type} {m : SailM α} {f : α → SailM β} (a : Keeps m) (b : ∀ x, Keeps (f x)) : Keeps (m >>= f) := fun s c => (bind' _ _ _).2 (mono (a s c) (fun x t h => b x t h) (fun _ _ h => h))
theorem keeps_pure {α : Type} (x : α) : Keeps (pure x : SailM α) := fun _ c => c
theorem keeps_ite {α : Type} (p : Prop) [Decidable p] {a b : SailM α} (ha : p → Keeps a) (hb : ¬ p → Keeps b) : Keeps (if p then a else b) := by split <;> rename_i h <;> first | exact ha h | exact hb h
theorem keeps_read (r : Register) : Keeps (readReg r) := fun _ c => c
theorem keeps_write (r : Register) (x : RegisterType r) (h : calm r = true) : Keeps (writeReg r x) := fun _ c => c.set r x h
theorem keeps_throw {α : Type} (e : X86S.exception) : Keeps (sailThrow e : SailM α) := fun _ c => c
theorem keeps_choose : Keeps (ptc_choose ()) := fun _ c => (choose _ _ _).2 ⟨c, c⟩
theorem keeps_fill (kind : PTCKind) (l : Nat) (a y e r : BitVec 64) (b : Bool) : Keeps (ptc_fill kind l a y e r b) := by
  intro s c
  have new (x : ptc_entry) (h : x.ptc_global = false) : Clean (s.set .ptc (x :: s.regs .ptc)) := c.cache _ fun e he l => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h
    · exact c.none e he l
  simp only [ptc_fill]
  simp [bind', choose, ite', ptc_cur_vpid, ptc_cur_pcid, ptc_cur_ep4ta, c.pge]
  repeat' first | exact new _ rfl | exact c | split | apply And.intro
theorem keeps_read8 (acc : x86_mem_acc) (a : BitVec 64) : Keeps (phys_read_acc (n := 64) acc a) := fun _ c => (read8 _ _ _ _ _ c.plain.ept c.plain.a20).2 c
theorem keeps_marks (acc : x86_mem_acc) (a b : BitVec 64) : Keeps (phys_set_bits_locked acc a b) := by
  unfold phys_set_bits_locked
  refine keeps_bind (keeps_read8 _ _) fun _ _ c => (write8 _ _ _ _ _ _ c.plain.ept c.plain.a20).2 (c.put _ _ _)
theorem keeps_remove (q : ptc_sel) : Keeps (ptc_invalidate q) := fun _ c => c.cache _ (remove_keeps q c.none)
/-- by the shape of the program -/
macro "keeps1" : tactic => `(tactic| first | with_reducible exact keeps_pure _ | with_reducible exact keeps_remove _ | with_reducible exact keeps_read _ | with_reducible exact keeps_write _ _ rfl | with_reducible exact keeps_throw _ | with_reducible exact keeps_fill _ _ _ _ _ _ _ | with_reducible exact keeps_read8 _ _ | with_reducible exact keeps_marks _ _ _ | with_reducible exact keeps_choose | with_reducible refine keeps_bind ?_ fun _ => ?_ | (with_reducible refine keeps_ite _ ?_ ?_ <;> intro _) | split)
macro "keeps" : tactic => `(tactic| repeat' keeps1)
theorem keeps_fault {α : Type} (x : BitVec 64) (e : BitVec 32) : Keeps (page_fault x e : SailM α) := by
  unfold page_fault ptc_sel_linear ptc_cur_vpid ptc_cur_pcid ptc_cur_ep4ta
  keeps
theorem keeps_code (a : PTAccess) (b c : Bool) : Keeps (mk_pf_error a b c) := by unfold mk_pf_error; keeps
theorem keeps_reserved (k : PTCKind) (l : Nat) (e : BitVec 64) : Keeps (pte_reserved k l e) := by unfold pte_reserved; keeps
theorem keeps_rights (r : BitVec 64) (a : PTAccess) : Keeps (check_pte_permissions r a) := by unfold check_pte_permissions; keeps
theorem keeps_walk (x : BitVec 64) (a : PTAccess) (l : Nat) : ∀ (t r : BitVec 64) (o : Option ptc_entry), Keeps (lin_walk .PTC_Paging4 x a t l r o) := by
  have f := fun (α : Type) e => keeps_fault (α := α) x e
  have g := keeps_code
  have h := keeps_reserved
  have i := keeps_rights
  induction l with
  | zero =>
    intro t r o; cases o <;> rw [lin_walk] <;> simp only [k1, Bool.false_and, Bool.false_eq_true, ite_false]
    all_goals repeat' first | with_reducible exact f _ _ | with_reducible exact g _ _ _ | with_reducible exact h _ _ _ | with_reducible exact i _ _ | exact absurd (by assumption : (((0 : Nat) : Int) >b 0) = true) (by decide) | keeps1
  | succ l ih =>
    have e : (((l + 1 : Nat) : Int) - 1).toNat = l := by omega
    intro t r o; cases o <;> rw [lin_walk] <;> simp only [k1, Bool.false_and, Bool.false_eq_true, ite_false]
    all_goals repeat' first | with_reducible exact f _ _ | with_reducible exact g _ _ _ | with_reducible exact h _ _ _ | with_reducible exact i _ _ | (rw [e]; exact ih _ _ _) | keeps1
theorem keeps_find (x : BitVec 64) (w b : Bool) (c : List ptc_entry) : Keeps (ptc_find c .PTC_Paging4 x w b) := by
  induction c with
  | nil => rw [ptc_find]; exact keeps_pure _
  | cons e c ih =>
    rw [ptc_find]; unfold ptc_usable ptc_cur_ep4ta ptc_cur_vpid ptc_cur_pcid
    repeat' first | exact ih | keeps1
/-- **an address goes through any page tables whatever**, with entries of the cache or without, with a fault or not: no global entry comes into the cache -/
theorem keeps_translate (x : BitVec 64) (a : PTAccess) : Keeps (translate_addr x a) := by
  intro s c
  have p := c.plain
  have w := fun t r o => keeps_walk x a 3 t r o
  have w' := fun l t r o => keeps_walk x a l t r o
  have n := fun w b c => keeps_find x w b c
  have h : Keeps (lin_translate .PTC_Paging4 x a) := by
    unfold lin_translate ptc_start
    repeat' first | with_reducible exact w _ _ _ | with_reducible exact w' _ _ _ _ | with_reducible exact n _ _ _ | keeps1
  simp [translate_addr, tlb_key, bind', ite', p.paging, p.long, p.four, __tlb_lookup]
  exact h s c
theorem keeps_read1 (acc : x86_mem_acc) (a : BitVec 64) : Keeps (phys_read_acc (n := 8) acc a) := by
  intro s c; simp [phys_read_acc, a20_mask, bind', c.plain.ept, c.plain.a20, mem_read_event]
  rw [sail_read]; simpa using c
/-- one byte of an instruction is fetched -/
theorem keeps_fetch : Keeps (fetch 1) := by
  intro s c
  have n (x : BitVec 64) : single_event_access x 1 acc_ifetch = true := by
    have a : (Sail.BitVec.extractLsb x 11 0).toNat < 4096 := (Sail.BitVec.extractLsb x 11 0).isLt
    simp only [single_event_access]; split
    · rename_i h
      have k : ((BitVec.toNatInt (Sail.BitVec.extractLsb x 11 0)) + 1 ≤b 4096) = true := decide_eq_true (by simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]; omega)
      rw [k] at h; cases h
    · rfl
  have r (x : BitVec 64) : Keeps (read_mem_linear (n := 8) x .PT_Execute) := by
    intro s c; simp [read_mem_linear, linear_acc, bind', ite', n]
    exact mono (keeps_translate x .PT_Execute s c) (fun _ u h => keeps_read1 _ _ u h) (fun _ _ h => h)
  simp [fetch, bind', ite', c.plain.mode, get_seg_base, CS, FS, GS, canon_eq _ _ c.plain]
  split
  · exact c
  · split
    · exact mono (r _ s c) (fun _ u h => h.set .decode_pos _ rfl) (fun _ _ h => h)
    · exact c
/-- two things that `m` does, each proved by itself -/
theorem both {α : Type} {m : SailM α} {Q R : α → St → Prop} {E F : X86S.exception → St → Prop} {s : St} (a : Runs m Q E s) (b : Runs m R F s) : Runs m (fun x u => (Q x u) ∧ (R x u)) (fun x u => (E x u) ∧ (F x u)) s := by
  induction m generalizing s with
  | pure x => exact ⟨a, b⟩
  | impure c k ih =>
    rcases c with (e | e) | n
    · cases e <;> simp_all [Runs]
    · cases e <;> simp only [Runs] at a b ⊢ <;> first | exact ih _ a b | exact a
    · exact ⟨a.1, fun c => ih _ (a.2 c) (b.2 c)⟩
/-- the next byte of code is `b`, whatever entry of the cache is used to read it. Nothing else changes but the place of the next byte, the cache, and perhaps memory (marks in the page tables of the firmware); `P` is what we know of the machine then -/
def Next (b : BitVec 8) (P : St → Prop) (s : St) : Prop := Runs (fetch 1) (fun a v => (a = b) ∧ (∀ r, r ≠ .ptc → r ≠ .decode_pos → v.regs r = s.regs r) ∧ (P v)) (fun _ _ => False) s
/-- **`mov cr, reg`** is read: ring 0, no prefix; the byte names the control register `n` and the register `rm` -/
theorem decoded (b : BitVec 8) (n rm : Nat) (P : St → Prop) (pfx : Prefixes) (h1 : pfx.has_lock = false) (h2 : pfx.rex_r = 0#1) (h3 : pfx.rex_b = 0#1) (zero : s.regs .cur_cpl = 0) (f : Next b P s)
    (e : (n, rm) = (((Sail.BitVec.extractLsb b 5 3).toNat), ((Sail.BitVec.extractLsb b 2 0).toNat))) (hn : n = 0 ∨ n = 3 ∨ n = 4) :
    Runs (decode_mov_cr pfx) (fun a v => (a = (n, rm)) ∧ (∀ r, r ≠ .ptc → r ≠ .decode_pos → v.regs r = s.regs r) ∧ (P v) ∧ (Clean s → Clean v)) (fun _ _ => False) s := by
  have g : Runs (fetch 1) (fun a v => (a = b) ∧ (∀ r, r ≠ .ptc → r ≠ .decode_pos → v.regs r = s.regs r) ∧ (P v) ∧ (Clean s → Clean v)) (fun _ _ => False) s := by
    by_cases c : Clean s
    · exact mono (both f (keeps_fetch s c)) (fun a v h => ⟨h.1.1, h.1.2.1, h.1.2.2, fun _ => h.2⟩) (fun _ _ h => h.1)
    · exact mono f (fun a v h => ⟨h.1, h.2.1, h.2.2, fun k => absurd k c⟩) (fun _ _ h => h)
  simp only [decode_mov_cr, bind']
  refine mono g (fun a v h => ?_) (fun _ _ h => h)
  obtain ⟨rfl, k, pv, cv⟩ := h
  have z : v.regs .cur_cpl = 0 := by rw [k _ (by decide) (by decide)]; exact zero
  simp only [Prod.mk.injEq] at e
  have t : ∀ y : BitVec (5 - 3 + 1), (bool_bit_forwards false +++ y : BitVec (1 + (5 - 3 + 1))).toNat = y.toNat := by decide
  have t' : ∀ y : BitVec (2 - 0 + 1), (0#1 +++ y : BitVec (1 + (2 - 0 + 1))).toNat = y.toNat := by decide
  simp [h1, h2, h3, z, bool_to_bit, bind', ite', BitVec.toNatInt, t, t', ← e.1, ← e.2]
  have c : ¬ (n = 1 ∨ (5 ≤ n ∧ ¬ n = 8)) := by omega
  simp only [show ((n : Int) = 1) = (n = 1) by simp; omega, show ((5 : Int) ≤ n) = (5 ≤ n) by simp; omega, show ((n : Int) = 8) = (n = 8) by simp; omega, c, ite_false]
  exact ⟨k, pv, cv⟩
/-- the processor at one of our three instructions: ring 0, 64-bit code, `x` in rax, and the last byte of the instruction is `b` -/
structure At (b : BitVec 8) (x : BitVec 64) (P : St → Prop) (s : St) : Prop where
  zero : s.regs .cur_cpl = 0
  rax : gpr s 0 = x
  root : s.regs .in_vmx_root = false
  lme : BitVec.access (s.regs .EFER) 8 = 1#1
  code : (s.regs .SegCache)[1]!.seg_l = 1#1
  next : Next b P s
theorem Plain.same {u : St} (p : Plain s) (h : ∀ r, r ≠ .ptc → r ≠ .decode_pos → u.regs r = s.regs r) : Plain u := by
  obtain ⟨a, b, c, d, e, f, g, i, j, k⟩ := p
  constructor <;> rw [h _ (by decide) (by decide)] <;> assumption
theorem Only.clean {c : Register} {v u : St} (o : Only c v u) (hc : c = .CR0 ∨ c = .CR4) (p : Plain v) (pg : BitVec.access (u.regs .CR0) 31 = 1#1) (c4 : BitVec.access (u.regs .CR4) 7 = 0#1 ∧ BitVec.access (u.regs .CR4) 12 = 0#1 ∧ BitVec.access (u.regs .CR4) 17 = 0#1) (g : NoGlobal (u.regs .ptc)) : Clean u := by
  obtain ⟨_, h⟩ := o
  have n (r : Register) (d : dull r = false) (a : r ≠ .CR0) (b : r ≠ .CR4) (e : r ≠ .ptc) : u.regs r = v.regs r := h r d (by rcases hc with rfl | rfl <;> assumption) e
  refine ⟨⟨?_, ?_, ?_, pg, ?_, ?_, c4.2.1, c4.2.2, ?_, ?_⟩, c4.1, g⟩ <;> rw [n _ rfl (by decide) (by decide) (by decide)]
  · exact p.ept
  · exact p.a20
  · exact p.vmx
  · exact p.long
  · exact p.nx
  · exact p.mode
  · exact p.free
/-- **our first instructions, in their order**: `mov cr4, rax`, `mov cr0, rax`, `mov cr3, rax`, and between them `m1` and `m2`, whatever they are, if they only leave the machine clean (`Keeps`) and bring it to the next of the three. What they may count on: the register now holds the number; `mov cr4` has taken entries out of the cache and put none in, `mov cr0` has left it alone; no other register has changed but flags. Then no old page entry is left that could be used: what the processor knows is what the new tables say, whatever stands there. Before, in the firmware's machine, either PGE was on, or the firmware has left no global entry -/
theorem first_known (pfx : Prefixes) (h1 : pfx.has_lock = false) (h2 : pfx.rex_r = 0#1) (h3 : pfx.rex_b = 0#1) (m1 m2 : SailM Unit) (k1 : Keeps m1) (k2 : Keeps m2) (x3 : BitVec 64) (small : x3.toNat < 2 ^ 39) (P Q : St → Prop) (p : Plain s)
    (before : BitVec.access (s.regs .CR4) 7 = 1#1 ∨ NoGlobal (s.regs .ptc))
    (a4 : At 0xE0 0x24 P s)
    (a0 : ∀ v u, P v → Only .CR4 v u → u.regs .CR4 = 0x24 → Fewer v u → Runs m1 (fun _ w => At 0xC0 0x80010035 Q w) (fun _ _ => False) u)
    (a3 : ∀ v u, Q v → Only .CR0 v u → u.regs .CR0 = 0x80010035 → u.regs .ptc = v.regs .ptc → Runs m2 (fun _ w => At 0xD8 x3 (fun _ => True) w) (fun _ _ => False) u) :
    Runs (do dispatch_2byte_gpr 34 pfx; m1; dispatch_2byte_gpr 34 pfx; m2; dispatch_2byte_gpr 34 pfx) (fun _ u => (u.regs .CR3 = x3) ∧ ∀ m, Known m (u.regs .ptc)) (fun _ _ => False) s := by
  have d4 : Runs (decode_mov_cr pfx) (fun a v => (a = (4, 0)) ∧ (Plain v) ∧ (gpr v 0 = 0x24) ∧ (v.regs .in_vmx_root = false) ∧ (BitVec.access (v.regs .CR4) 7 = 1#1 ∨ NoGlobal (v.regs .ptc)) ∧ ((P v) ∧ (Plain v))) (fun _ _ => False) s := by
    refine mono (decoded 0xE0 4 0 P pfx h1 h2 h3 a4.zero a4.next (by decide) (by decide)) (fun a v h => ?_) (fun _ _ h => h)
    obtain ⟨e, k, pv, c⟩ := h
    have pl := p.same k
    refine ⟨e, pl, by rw [gpr, k _ (by decide) (by decide)]; exact a4.rax, by rw [k _ (by decide) (by decide)]; exact a4.root, ?_, pv, pl⟩
    rcases one (BitVec.access (s.regs .CR4) 7) with z | z
    · exact .inr (c ⟨p, z, before.resolve_left (by rw [z]; decide)⟩).none
    · exact .inl (by rw [k _ (by decide) (by decide)]; exact z)
  refine (bind' _ _ _).2 (mono (cr4_clean pfx 0 0x24 (by decide) (by decide) (by decide) (by decide) (by decide) _ d4) (fun _ u h => ?_) (fun _ _ h => h))
  obtain ⟨e4, g4, v, ⟨pv, pl⟩, o4, f4⟩ := h
  have c4 : Clean u := o4.clean (.inr rfl) pl (by rw [o4.2 _ rfl (by decide) (by decide)]; exact pl.paging) (by rw [e4]; decide) g4
  refine (bind' _ _ _).2 (mono (both (a0 v u pv o4 e4 f4) (k1 u c4)) (fun _ w h => ?_) (fun _ _ h => h.1))
  obtain ⟨a, c⟩ := h
  have d0 : Runs (decode_mov_cr pfx) (fun a v => (a = (0, 0)) ∧ (Plain v) ∧ (gpr v 0 = 0x80010035) ∧ (v.regs .in_vmx_root = false) ∧ (BitVec.access (v.regs .EFER) 8 = 1#1) ∧ ((v.regs .SegCache)[1]!.seg_l = 1#1) ∧ ((Q v) ∧ (Clean v))) (fun _ _ => False) w := by
    refine mono (decoded 0xC0 0 0 Q pfx h1 h2 h3 a.zero a.next (by decide) (by decide)) (fun a' v h => ?_) (fun _ _ h => h)
    obtain ⟨e, k, pv, cc⟩ := h
    exact ⟨e, (cc c).plain, by rw [gpr, k _ (by decide) (by decide)]; exact a.rax, by rw [k _ (by decide) (by decide)]; exact a.root, by rw [k _ (by decide) (by decide)]; exact a.lme, by rw [k _ (by decide) (by decide)]; exact a.code, pv, cc c⟩
  refine (bind' _ _ _).2 (mono (cr0_sets pfx 0 0x80010035 (by decide) (by decide) (by decide) (by decide) (by decide) _ d0) (fun _ u h => ?_) (fun _ _ h => h))
  obtain ⟨e0, v, ⟨qv, cv⟩, o0, same⟩ := h
  have r4 : u.regs .CR4 = v.regs .CR4 := o0.2 _ rfl (by decide) (by decide)
  have c0 : Clean u := o0.clean (.inl rfl) cv.plain (by rw [e0]; decide) (by rw [r4]; exact ⟨cv.pge, cv.plain.four, cv.plain.pcid⟩) (by rw [same]; exact cv.none)
  refine (bind' _ _ _).2 (mono (both (a3 v u qv o0 e0 same) (k2 u c0)) (fun _ w h => ?_) (fun _ _ h => h.1))
  obtain ⟨a, c⟩ := h
  refine mono (cr3_forgets pfx 0 x3 small (fun _ => True) ?_) (fun _ u h => ⟨h.1, fun m => known_empty m h.2.1⟩) (fun _ _ h => h)
  refine mono (decoded 0xD8 3 0 _ pfx h1 h2 h3 a.zero a.next (by decide) (by decide)) (fun a' v h => ?_) (fun _ _ h => h)
  obtain ⟨e, k, _, cc⟩ := h
  exact ⟨e, (cc c).plain, by rw [gpr, k _ (by decide) (by decide)]; exact a.rax, (cc c).none, trivial⟩
end Runs
