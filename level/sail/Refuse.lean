-- SPDX-License-Identifier: GPL-2.0-only
import Whole
import Faults
/-! # A trap that is refused: the same fault in Level.lean and in the model, and what comes of it -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
variable {m : Tables} {s : St}
/-- bit 0 of the code: the program has not asked for this -/
def extOf (kind : EventKind) : BitVec 32 := if (kind == .EV_SoftwareInt) = true then 0#32 else 1#32
/-- the code that names gate `n` -/
def gateErr (n : Nat) (kind : EventKind) : BitVec 32 := BitVec.ofNat 32 (n * 8 + 2) ||| extOf kind
/-- the gate itself is good -/
structure Fit (s : St) (kind : EventKind) (g : IDTGate) : Prop where
  system : g.gate_s = 0#1
  kind' : g.gate_type = 14#4 ∨ g.gate_type = 15#4
  ring : ¬ ((kind = .EV_SoftwareInt) ∧ (g.gate_dpl < s.regs .cur_cpl))
  present : g.gate_present = true
/-- a line that no trap may lead to: no code for 64 bits, or of an outer ring -/
def Wrong (s : St) (d : SegDescCache) : Prop := d.seg_s = 0#1 ∨ BitVec.access d.seg_type 3 = 0#1 ∨ d.seg_l = 0#1 ∨ d.seg_db = 1#1 ∨ s.regs .cur_cpl < d.seg_dpl
/-- each way in which a gate or its line can be refused -/
inductive GateBad (m : Tables) (s : St) (n : Nat) (kind : EventKind) (g : IDTGate) : X86S.exception → Prop
  | kind' : (g.gate_s = 1#1 ∨ (g.gate_type ≠ 14#4 ∧ g.gate_type ≠ 15#4)) → GateBad m s n kind g (.Fault (13, gateErr n kind))
  | ring : g.gate_s = 0#1 → (g.gate_type = 14#4 ∨ g.gate_type = 15#4) → kind = .EV_SoftwareInt → g.gate_dpl < s.regs .cur_cpl → GateBad m s n kind g (.Fault (13, gateErr n kind))
  | absent : g.gate_s = 0#1 → (g.gate_type = 14#4 ∨ g.gate_type = 15#4) → ¬ ((kind = .EV_SoftwareInt) ∧ (g.gate_dpl < s.regs .cur_cpl)) → g.gate_present = false → GateBad m s n kind g (.Fault (11, gateErr n kind))
  | none : Fit s kind g → Sail.BitVec.extractLsb g.gate_sel 15 2 = 0#14 → GateBad m s n kind g (.Fault (13, extOf kind))
  | out : Fit s kind g → Sail.BitVec.extractLsb g.gate_sel 15 2 ≠ 0#14 → Out s g.gate_sel → GateBad m s n kind g (.Fault (13, err g.gate_sel ||| extOf kind))
  | line (d : BitVec 64) : Fit s kind g → Sail.BitVec.extractLsb g.gate_sel 15 2 ≠ 0#14 → Line m s g.gate_sel d → Wrong s (descOf d) → GateBad m s n kind g (.Fault (13, err g.gate_sel ||| extOf kind))
  | away (d : BitVec 64) : Fit s kind g → Sail.BitVec.extractLsb g.gate_sel 15 2 ≠ 0#14 → Line m s g.gate_sel d → ¬ Wrong s (descOf d) → (descOf d).seg_present = 0#1 → GateBad m s n kind g (.Fault (11, err g.gate_sel ||| extOf kind))
/-- and the number itself can lie outside of the table -/
inductive UpBad (m : Tables) (s : St) (n : Nat) (kind : EventKind) : X86S.exception → Prop
  | out : (s.regs .IDTR_limit).toNat < 16 * n + 15 → UpBad m s n kind (.Fault (13, gateErr n kind))
  | gate (a b : BitVec 64) (e : X86S.exception) : 16 * n + 15 ≤ (s.regs .IDTR_limit).toNat → Own m (s.regs .IDTR_base + BitVec.ofNat 64 (16 * n)) a → Own m (s.regs .IDTR_base + BitVec.ofNat 64 (16 * n) + 8#64) b →
      GateBad m s n kind (gateOf a b) e → UpBad m s n kind e
theorem out_bounds (sel : BitVec 16) (ldt : s.regs .LDTR_valid = false) (o : Out s sel) (Q : Bool → St → Prop) (E) : Runs (descriptor_in_bounds sel) Q E s ↔ Q false s := by
  simp only [descriptor_in_bounds, descriptor_bytes_in_bounds]
  rcases one (BitVec.access sel 2) with z | z
  · have n : ¬ (BitVec.toNatInt (sel &&& 65528#16) + 8 - 1 ≤ BitVec.toNatInt (zero_extend (m := 32) (s.regs .GDTR_limit))) := by
      have i : (s.regs .GDTR_limit).toNat < (sel &&& 0xFFF8#16).toNat + 7 := by
        rcases o with o | o
        · rw [z] at o; cases o
        · exact o
      have := (s.regs .GDTR_limit).isLt
      simp [BitVec.toNatInt, zero_extend, Sail.BitVec.zeroExtend] at *; omega
    simp [bind', ite', z, n, ldt]
  · simp [bind', ite', z, ldt]
set_option maxHeartbeats 2000000 in
theorem up_fails (h : Sit m s) (ldt : s.regs .LDTR_valid = false) (n : Nat) (hn : n < 256) (code : BitVec 32) (kind : EventKind) (e : X86S.exception) (b : UpBad m s n kind e) (Q) :
    Runs (deliver_exception_ia32e n code kind) Q (fun e' u => (e' = e) ∧ ∃ p, (Known m p) ∧ (u = (s.set .sw_return_rip none).set .ptc p)) s := by
  simp only [deliver_exception_ia32e]
  have rr : ∀ (Q : BitVec 64 → St → Prop) (E), (∀ x, Q x s) → Runs (match s.regs .sw_return_rip with | some x => pure x | none => readReg .RIP) Q E s := fun Q E q => by
    split <;> exact q _
  have ge : (to_bits (l := 32) ((n : Int) * 8 + 2).toNat) ||| (if (kind == .EV_SoftwareInt) = true then 0#32 else 1#32) = gateErr n kind := by
    rw [bits_of, show ((n : Int) * 8 + 2).toNat = n * 8 + 2 by omega]; rfl
  simp [bind', ite', read_segreg, CS, SS, read_gpr, RSP, flags_read h.plain.mode]
  refine rr _ _ fun rip => ?_
  have h1 := h.set .sw_return_rip none rfl
  have here : ∃ p, (Known m p) ∧ (s.set .sw_return_rip none = (s.set .sw_return_rip none).set .ptc p) := ⟨_, h1.known, (St.set_self _ _).symm⟩
  cases b with
  | out o =>
    have i1 : BitVec.toNatInt (s.regs .IDTR_limit) < (n : Int) * 16 + 15 := by rw [show BitVec.toNatInt (s.regs .IDTR_limit) = ((s.regs .IDTR_limit).toNat : Int) from rfl]; omega
    simp [bind', ite', flags_read, h.plain.mode, i1, raise_GP]
    exact ⟨⟨rfl, ge⟩, here⟩
  | gate a b _ lim o2 o3 bad =>
    have i1 : ¬ BitVec.toNatInt (s.regs .IDTR_limit) < (n : Int) * 16 + 15 := by rw [show BitVec.toNatInt (s.regs .IDTR_limit) = ((s.regs .IDTR_limit).toNat : Int) from rfl]; omega
    simp [bind', ite', flags_read, h.plain.mode, i1]
    refine gate_read h1 n hn (by simpa using o2) (by simpa using o3) _ _ fun c hc => ?_
    have h2 := h1.cache c hc
    generalize hg : gateOf a b = g at *
    have now : ∃ p, (Known m p) ∧ ((s.set .sw_return_rip none).set .ptc c = (s.set .sw_return_rip none).set .ptc p) := ⟨c, hc, rfl⟩
    have ty (g : IDTGate) (k : g.gate_type = 14#4 ∨ g.gate_type = 15#4) : ¬ (¬ g.gate_type = 14#4 ∧ ¬ g.gate_type = 15#4) := by rintro ⟨x, y⟩; exact k.elim x y
    have soft {x y : BitVec 32} (k : kind = .EV_SoftwareInt) : (if (kind == .EV_SoftwareInt) = true then x else y) = x := by subst k; rfl
    have l2 := fun {d : BitVec 64} (l : Line m s g.gate_sel d) => line_ptc (line_ptc l .sw_return_rip none (.inl rfl) (by decide)) .ptc c (.inr rfl) (by decide)
    have o2 := fun (o : Out s g.gate_sel) => show Out ((s.set .sw_return_rip none).set .ptc c) g.gate_sel from o.imp id (fun z => by simpa using z)
    have ld2 : ((s.set .sw_return_rip none).set .ptc c).regs .LDTR_valid = false := by simpa using ldt
    cases bad with
    | kind' k =>
      have k' : g.gate_s = 1#1 ∨ ¬ g.gate_type = 14#4 ∧ ¬ g.gate_type = 15#4 := k
      simp [k', raise_GP]; exact ⟨⟨rfl, ge⟩, now⟩
    | ring k1 k2 k3 k4 =>
      simp [k1, ty g k2, k3, k4, raise_GP]; exact ⟨⟨rfl, by subst k3; simpa using ge⟩, now⟩
    | absent k1 k2 k3 k4 =>
      simp [k1, ty g k2, k3, k4]; exact ⟨⟨rfl, ge⟩, now⟩
    | none f k =>
      simp [f.system, ty g f.kind', f.ring, f.present, k, zeros, raise_GP]; exact ⟨⟨rfl, rfl⟩, now⟩
    | out f k o =>
      simp [f.system, ty g f.kind', f.ring, f.present, k, zeros, raise_GP, out_bounds _ ld2 (o2 o)]; exact ⟨⟨rfl, rfl⟩, now⟩
    | line d f k l w =>
      simp [f.system, ty g f.kind', f.ring, f.present, k, zeros, raise_GP, bounds _ (l2 l)]
      refine descriptor h2 _ _ (l2 l) _ _ fun c' hc' => ?_
      rw [St.set_set]
      have w' : (descOf d).seg_s = 0#1 ∨ BitVec.access (descOf d).seg_type 3 = 0#1 ∨ (descOf d).seg_l = 0#1 ∨ (descOf d).seg_db = 1#1 ∨ s.regs .cur_cpl < (descOf d).seg_dpl := w
      simp [w']; exact ⟨⟨rfl, rfl⟩, c', hc', rfl⟩
    | away d f k l w a =>
      simp [f.system, ty g f.kind', f.ring, f.present, k, zeros, bounds _ (l2 l)]
      refine descriptor h2 _ _ (l2 l) _ _ fun c' hc' => ?_
      rw [St.set_set]
      have w' : ¬ ((descOf d).seg_s = 0#1 ∨ BitVec.access (descOf d).seg_type 3 = 0#1 ∨ (descOf d).seg_l = 0#1 ∨ (descOf d).seg_db = 1#1 ∨ s.regs .cur_cpl < (descOf d).seg_dpl) := w
      rw [ite_eq_right w']; simp [a]; exact ⟨⟨rfl, rfl⟩, c', hc', rfl⟩
/-! ## Level.lean says the same -/
variable {U : Type} {t : St} {ip : BitVec 64} {l : Level.State U} {phys tlo thi : Nat} {free : Nat → Nat → Bool}
/-- EXT, as Level.lean has it -/
def extra (kind : EventKind) : Nat := if causeOf kind = .asked then 0 else 1
theorem with_ext (x : Nat) (kind : EventKind) (h : x < 2 ^ 31) (e : x % 2 = 0) : BitVec.ofNat 32 x ||| extOf kind = BitVec.ofNat 32 (x + extra kind) := by
  have o := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) (x / 2)
  rw [show 2 ^ 1 * (x / 2) = x by omega] at o
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
  cases kind <;> simp [extOf, extra, causeOf] <;> omega
section
attribute [local irreducible] Level.State.there Level.State.writable Level.State.write Level.line Level.named Level.State.read Level.canonical Level.bits Level.bit Level.isCode Level.present Level.long Level.marked Level.conforming Level.ringOf Level.about Level.entered Level.gate
/-- each way in which `trap` in Level.lean ends in a fault; `g`, `c`: the gate and its line -/
inductive Sent (l : Level.State U) (kind : EventKind) (n : Nat) (g : Level.Gate) (c : Nat) : Nat → Nat → Prop
  | out : l.rights.idtLast < 16 * n + 15 → Sent l kind n g c 13 (8 * n + 2 + extra kind)
  | kind' : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → g.kind ≠ 14 → g.kind ≠ 15 → Sent l kind n g c 13 (8 * n + 2 + extra kind)
  | ring : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → (g.kind = 14 ∨ g.kind = 15) → causeOf kind = .asked → g.ring < l.ring → Sent l kind n g c 13 (8 * n + 2 + extra kind)
  | absent : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → (g.kind = 14 ∨ g.kind = 15) → ¬ (causeOf kind = .asked ∧ g.ring < l.ring) → g.present = false → Sent l kind n g c 11 (8 * n + 2 + extra kind)
  | none : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → (g.kind = 14 ∨ g.kind = 15) → ¬ (causeOf kind = .asked ∧ g.ring < l.ring) → g.present = true → g.cs / 4 = 0 → Sent l kind n g c 13 (extra kind)
  | noline : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → (g.kind = 14 ∨ g.kind = 15) → ¬ (causeOf kind = .asked ∧ g.ring < l.ring) → g.present = true → g.cs / 4 ≠ 0 → Level.named l g.cs = false → Sent l kind n g c 13 (Level.about g.cs + extra kind)
  | line : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → (g.kind = 14 ∨ g.kind = 15) → ¬ (causeOf kind = .asked ∧ g.ring < l.ring) → g.present = true → g.cs / 4 ≠ 0 → Level.named l g.cs = true →
      l.there (l.rights.gdt + g.cs / 8 * 8) 8 = true → (Level.isCode c = false ∨ l.ring < Level.ringOf c ∨ Level.long c = false) → Sent l kind n g c 13 (Level.about g.cs + extra kind)
  | away : l.there (l.rights.idt + 16 * n) 16 = true → 16 * n + 15 ≤ l.rights.idtLast → (g.kind = 14 ∨ g.kind = 15) → ¬ (causeOf kind = .asked ∧ g.ring < l.ring) → g.present = true → g.cs / 4 ≠ 0 → Level.named l g.cs = true →
      l.there (l.rights.gdt + g.cs / 8 * 8) 8 = true → Level.isCode c = true → Level.ringOf c ≤ l.ring → Level.long c = true → Level.present c = false → Sent l kind n g c 11 (Level.about g.cs + extra kind)
theorem sent {kind : EventKind} {n rip n2 c2 : Nat} {code : Option Nat} (g : Level.trap l (causeOf kind) n rip code = .fault n2 c2) : Sent l kind n (Level.gate l n) (Level.line l (Level.gate l n).cs) n2 c2 := by
  unfold Level.trap at g
  extract_lets q c new ext k changed sp top L t' at g
  have ex : ext = extra kind := rfl
  rcases pick g with ⟨a1, g⟩ | ⟨a1, g⟩
  · cases g; rw [ex]; exact .out a1
  have a1 := Nat.le_of_not_lt a1
  rcases pick g with ⟨a2, g⟩ | ⟨a2, g⟩
  · cases g
  simp at a2
  rcases pick g with ⟨a3, g⟩ | ⟨a3, g⟩
  · cases g; rw [ex]; exact .kind' a2 a1 a3.1 a3.2
  have a3 : q.kind = 14 ∨ q.kind = 15 := by omega
  rcases pick g with ⟨a4, g⟩ | ⟨a4, g⟩
  · cases g
    have : extra kind = 0 := by unfold extra; rw [ite_eq_left a4.1]
    have s := Sent.ring (l := l) (c := c) a2 a1 a3 a4.1 a4.2; rw [this] at s; exact s
  rcases pick g with ⟨a5, g⟩ | ⟨a5, g⟩
  · cases g; rw [ex]; exact .absent a2 a1 a3 a4 (by simpa using a5)
  have a5 : q.present = true := by simpa using a5
  rcases pick g with ⟨a6, g⟩ | ⟨a6, g⟩
  · obtain ⟨g1, g2⟩ := Level.Answer.fault.inj g; rw [← g1, ← g2, ex]; exact .none a2 a1 a3 a4 a5 a6
  rcases pick g with ⟨a7, g⟩ | ⟨a7, g⟩
  · cases g; rw [ex]; exact .noline a2 a1 a3 a4 a5 a6 (by simpa using a7)
  have a7 : Level.named l q.cs = true := by simpa using a7
  rcases pick g with ⟨a8, g⟩ | ⟨a8, g⟩
  · cases g
  have a8 : l.there (l.rights.gdt + q.cs / 8 * 8) 8 = true := by simpa using a8
  rcases pick g with ⟨a9, g⟩ | ⟨a9, g⟩
  · cases g; rw [ex]; exact .line a2 a1 a3 a4 a5 a6 a7 a8 (a9.imp (fun z => by simpa using z) .inl)
  simp at a9
  rcases pick g with ⟨a10, g⟩ | ⟨a10, g⟩
  · cases g
  rcases pick g with ⟨a11, g⟩ | ⟨a11, g⟩
  · cases g; rw [ex]
    have a11 : Level.present c = false := by simpa using a11
    exact .away a2 a1 a3 a4 a5 a6 a7 a8 a9.1 a9.2 (by rcases h : Level.long c with _ | _
                                                      · exact absurd ⟨by rw [a11]; rfl, by rw [h]; rfl⟩ a10
                                                      · rfl) a11
  rcases pick g with ⟨a12, g⟩ | ⟨a12, g⟩
  · cases g; rw [ex]; exact .line a2 a1 a3 a4 a5 a6 a7 a8 (.inr (.inr (by simpa using a12)))
  rcases pick g with ⟨_, g⟩ | ⟨_, g⟩
  · cases g
  rcases pick g with ⟨_, g⟩ | ⟨_, g⟩
  · cases g
  rcases pick g with ⟨_, g⟩ | ⟨_, g⟩ <;> cases g
end
/-- **a trap that Level.lean refuses is the same fault in the model**, with the same number and code; by then nothing has changed but what the program cannot see -/
theorem trap_refused (h : Shows t ip l) (o : Ours t l phys tlo thi free) (ldt : t.regs .LDTR_valid = false) (n : Nat) (hn : n < 256) (code : BitVec 32) (kind : EventKind) (ai : l.rights.idt % 8 = 0) (ag : l.rights.gdt % 8 = 0) {rip n2 c2 : Nat} {cd : Option Nat}
    (g : Level.trap l (causeOf kind) n rip cd = .fault n2 c2) :
    Runs (deliver_exception_ia32e n code kind) (fun _ _ => False) (fun e u => (e = .Fault (n2, BitVec.ofNat 32 c2)) ∧ ∃ p, (Known t.tables p) ∧ (u = (t.set .sw_return_rip none).set .ptc p)) t := by
  refine up_fails ⟨rfl, o.plain, o.known, o.quiet⟩ ldt n hn code kind _ ?_ _
  have D := sent g
  have ge : gateErr n kind = BitVec.ofNat 32 (8 * n + 2 + extra kind) := by rw [gateErr, show n * 8 + 2 = 8 * n + 2 by omega]; exact with_ext _ _ (by omega) (by omega)
  have ie := h.idt.2
  by_cases lim : l.rights.idtLast < 16 * n + 15
  · cases D with
    | out => rw [← ge]; exact .out (by rw [← ie]; exact lim)
    | kind' _ a => omega
    | ring _ a => omega
    | absent _ a => omega
    | none _ a => omega
    | noline _ a => omega
    | line _ a => omega
    | away _ a => omega
  have idt : l.there (l.rights.idt + 16 * n) 16 = true := by cases D <;> first | assumption | (exact absurd (by assumption) lim)
  have lim : 16 * n + 15 ≤ l.rights.idtLast := Nat.le_of_not_lt lim
  -- the gate, as in `trap_agrees`
  have low0 := there_low idt (i := 15) (by omega)
  have x0 : (t.regs .IDTR_base + BitVec.ofNat 64 (16 * n)).toNat = l.rights.idt + 16 * n := by rw [BitVec.toNat_add, ← h.idt.1, BitVec.toNat_ofNat]; omega
  have x1 : (t.regs .IDTR_base + BitVec.ofNat 64 (16 * n) + 8#64).toNat = l.rights.idt + 16 * n + 8 := by rw [BitVec.toNat_add, x0]; simp; omega
  have t0 := there_part idt (i := 0) (k := 8) (by omega)
  have t1 := there_part idt (i := 8) (k := 8) (by omega)
  rw [Nat.add_zero, ← x0] at t0
  rw [← x1] at t1
  have w0 := own_of h o _ (by rw [x0]; omega) t0
  have w1 := own_of h o _ (by rw [x1]; omega) t1
  have r0 := read_lt h o _ (by rw [x0]; omega) t0
  have r1 := read_lt h o _ (by rw [x1]; omega) t1
  rw [x0] at w0 r0
  rw [x1] at w1 r1
  generalize ha : BitVec.ofNat 64 (l.read (l.rights.idt + 16 * n)) = a at *
  generalize hb : BitVec.ofNat 64 (l.read (l.rights.idt + 16 * n + 8)) = b at *
  have na : a.toNat = l.read (l.rights.idt + 16 * n) := by rw [← ha, BitVec.toNat_ofNat]; omega
  have nb : b.toNat = l.read (l.rights.idt + 16 * n + 8) := by rw [← hb, BitVec.toNat_ofNat]; omega
  obtain ⟨_, g2, _, g4, g5, g6⟩ := gate_bits a b
  rw [na] at g2 g4 g5 g6
  change _ = (Level.gate l n).cs at g2
  change _ = (Level.gate l n).kind at g4
  change _ = (Level.gate l n).ring at g5
  change _ = (Level.gate l n).present at g6
  refine .gate a b _ (by rw [← ie]; exact lim) w0 w1 ?_
  generalize Level.gate l n = G at *
  generalize gateOf a b = q at *
  have s1 := q.gate_s.isLt; have s2 := q.gate_type.isLt
  have ty (k : G.kind = 14 ∨ G.kind = 15) : (q.gate_s = 0#1) ∧ (q.gate_type = 14#4 ∨ q.gate_type = 15#4) := by
    refine ⟨BitVec.eq_of_toNat_eq (by show _ = 0; omega), ?_⟩
    rcases k with k | k
    · exact .inl (BitVec.eq_of_toNat_eq (by show _ = 14; omega))
    · exact .inr (BitVec.eq_of_toNat_eq (by show _ = 15; omega))
  have rg : t.regs .cur_cpl = l.ring := h.ring
  have soft : causeOf kind = .asked ↔ kind = .EV_SoftwareInt := by cases kind <;> simp [causeOf]
  have rn (k : ¬ (causeOf kind = .asked ∧ G.ring < l.ring)) : ¬ ((kind = .EV_SoftwareInt) ∧ (q.gate_dpl < t.regs .cur_cpl)) := by rw [rg, g5, ← soft]; exact k
  have ab : err q.gate_sel ||| extOf kind = BitVec.ofNat 32 (Level.about G.cs + extra kind) := by
    have := q.gate_sel.isLt
    rw [err_about, g2]; exact with_ext _ _ (by unfold Level.about; omega) (by unfold Level.about; omega)
  have nz (k : G.cs / 4 ≠ 0) : Sail.BitVec.extractLsb q.gate_sel 15 2 ≠ 0#14 := by rw [ne_eq, (sel_bits _).1, g2]; exact k
  have ln (nm : Level.named l G.cs = true) (tg : l.there (l.rights.gdt + G.cs / 8 * 8) 8 = true) : (Line t.tables t q.gate_sel (BitVec.ofNat 64 (Level.line l G.cs))) ∧ ((BitVec.ofNat 64 (Level.line l G.cs)).toNat = Level.line l G.cs) := by
    rw [← g2] at nm tg ⊢
    exact ⟨line_of h o q.gate_sel ag nm tg, line_nat h o q.gate_sel ag tg⟩
  cases D with
  | out k => omega
  | kind' _ _ k1 k2 =>
    rw [← ge]; refine .kind' ?_
    rcases one q.gate_s with z | z
    · refine .inr ⟨fun e => k1 ?_, fun e => k2 ?_⟩ <;> rw [← g4, z, e] <;> rfl
    · exact .inl z
  | ring _ _ k1 k2 k3 => rw [← ge]; exact .ring (ty k1).1 (ty k1).2 (soft.1 k2) (by rw [rg, g5]; exact k3)
  | absent _ _ k1 k2 k3 => rw [← ge]; exact .absent (ty k1).1 (ty k1).2 (rn k2) (by rw [g6]; exact k3)
  | none _ _ k1 k2 k3 k4 =>
    have := with_ext 0 kind (by decide) rfl
    rw [Nat.zero_add] at this; rw [← this, show BitVec.ofNat 32 0 ||| extOf kind = extOf kind by simp]
    exact .none ⟨(ty k1).1, (ty k1).2, rn k2, by rw [g6]; exact k3⟩ ((sel_bits _).1.2 (by rw [g2]; exact k4))
  | noline _ _ k1 k2 k3 k4 k5 => rw [← ab]; exact .out ⟨(ty k1).1, (ty k1).2, rn k2, by rw [g6]; exact k3⟩ (nz k4) (out_of h _ (by rw [g2]; exact k5))
  | line _ _ k1 k2 k3 k4 k5 k6 k7 =>
    obtain ⟨l1, l2⟩ := ln k5 k6
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := line_bits (BitVec.ofNat 64 (Level.line l G.cs))
    rw [l2] at b1 b2 b3 b4 b5 b6
    rw [← ab]; refine .line _ ⟨(ty k1).1, (ty k1).2, rn k2, by rw [g6]; exact k3⟩ (nz k4) l1 ?_
    unfold Wrong
    rw [not_one, b1, not_one, b2 3 (by omega), not_one, b5, b6, b3, rg]
    simp only [Level.isCode, Level.long, Bool.decide_and, Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at k7
    rcases k7 with (k | k) | k | (k | k)
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr (.inr (.inr k)))
    · exact .inr (.inr (.inl k))
    · exact .inr (.inr (.inr (.inl (by simpa using k))))
  | away _ _ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 =>
    obtain ⟨l1, l2⟩ := ln k5 k6
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := line_bits (BitVec.ofNat 64 (Level.line l G.cs))
    rw [l2] at b1 b2 b3 b4 b5 b6
    rw [← ab]; refine .away _ ⟨(ty k1).1, (ty k1).2, rn k2, by rw [g6]; exact k3⟩ (nz k4) l1 ?_ ?_
    · unfold Wrong
      rw [not_one, b1, not_one, b2 3 (by omega), not_one, b5, b6, b3, rg]
      simp [Level.isCode, Level.long] at k7 k9
      simp [k7, k9, k8]
    · rw [not_one, b4]; simpa [Level.present] using k10
/-- **a trap that is refused, to the end**: an event of the harmless kind (`int n`, an interrupt) whose gate Level.lean refuses with fault `n2` comes in the model where Level.lean sends the fault `n2`, with the instruction itself as the place to go back to -/
theorem refused_delivered (h : Shows t ip l) (o : Ours t l phys tlo thi free) (ca : Calm t) (ldt : t.regs .LDTR_valid = false) (n : Nat) (hn : n < 256) (code : BitVec 32) (kind : EventKind) (harmless : classOf n kind = .EC_Benign) (k1 : ¬ (kind = .EV_Exception ∧ n = 1))
    (ai : l.rights.idt % 8 = 0) (ag : l.rights.gdt % 8 = 0) (at' : (l.rights.tss + 4) % 8 = 0) {rip n2 c2 : Nat} {cd : Option Nat} {l' : Level.State U} (small : c2 < 2 ^ 32) (aw : Away l n2 tlo thi)
    (g : Level.trap (armed l n kind) (causeOf kind) n rip cd = .fault n2 c2)
    (g2 : Level.trap (armed (armed l n kind) n2 .EV_Exception) .other n2 (t.regs .RIP).toNat (some c2) = .goes l') :
    Runs (deliver_exception n code kind) (fun _ u => (Shows u (u.regs .RIP) l') ∧ (Ours u l' phys tlo thi free) ∧ (Calm u) ∧ (∀ r, lifted r = false → kept r = false → u.regs r = t.regs r)) (fun _ _ => False) t := by
  have arm (l : Level.State U) (n : Nat) (kind : EventKind) (k : Nat) : ((armed l n kind).rights = l.rights) ∧ (Away l k tlo thi → Away (armed l n kind) k tlo thi) := by unfold armed; split <;> exact ⟨rfl, id⟩
  have n2' : n2 = 13 ∨ n2 = 11 := by have := sent g; cases this <;> simp
  refine deliver 64 n code kind _ _ o.plain (.inl ca.deep) ca.next.1 ca.next.2 fun s S => ?_
  obtain ⟨h', o'⟩ := ready S h o
  refine mono (trap_refused h' o' (by rw [S.rest _ rfl (by decide)]; exact ldt) n hn code kind (by rw [(arm l n kind 0).1]; exact ai) (by rw [(arm l n kind 0).1]; exact ag) g) (fun _ _ f => f.elim) (fun e u hu => ?_)
  obtain ⟨rfl, p, kp, hu⟩ := hu
  refine ⟨n2, _, rfl, by decide, fun r hr => ?_⟩
  have hr : r = none := hr.resolve_left k1
  subst hr
  generalize hv : (u.set .cur_cpl (t.regs .cur_cpl)).set .sw_return_rip none = v
  have vr (r : Register) (a : r ≠ .ptc) (b : r ≠ .sw_return_rip) : v.regs r = s.regs r := by
    rw [← hv, other _ _ _ (Ne.symm b)]
    by_cases c : Register.cur_cpl = r
    · subst c; rw [same]; exact (S.rest _ rfl (by decide)).symm
    · rw [other _ _ _ c, hu, other _ _ _ (Ne.symm a), other _ _ _ (Ne.symm b)]
  have vp : v.regs .ptc = p := by rw [← hv, other _ _ _ (by decide), other _ _ _ (by decide), hu, same]
  have L : Like s v := ⟨by rw [← hv, hu]; rfl, fun r hr => vr r (by rintro rfl; cases hr) (by rintro rfl; cases hr)⟩
  have hv' := L.shows o'.plain.mode h'
  have ov := L.ours o' (by rw [vp]; exact kp)
  have vb : v.back = t.regs .RIP := by
    have : v.regs .sw_return_rip = none := by rw [← hv, same]
    unfold St.back; rw [this]; exact (vr _ (by decide) (by decide)).trans (S.rest _ rfl (by decide))
  refine deliver (64 - 1) n2 _ .EV_Exception _ _ ov.plain (.inr ⟨by rw [vr _ (by decide) (by decide)]; exact S.deep, by rw [vr _ (by decide) (by decide), S.cls]; exact harmless⟩) (by rw [vr _ (by decide) (by decide)]; exact S.calm.1) (by rw [vr _ (by decide) (by decide)]; exact S.calm.2) fun s2 S2 => ?_
  obtain ⟨h2, o2⟩ := ready S2 hv' ov
  have bk : s2.back = t.regs .RIP := by rw [← vb]; unfold St.back; rw [S2.rest _ rfl (by decide), S2.rest _ rfl (by decide)]
  have a1 := arm l n kind n2; have a2 := arm (armed l n kind) n2 .EV_Exception n2
  have cd2 : (if coded n2 .EV_Exception then some (BitVec.ofNat 32 c2).toNat else none) = some c2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; rcases n2' with rfl | rfl <;> rfl
  refine mono (trap_agrees h2 o2 n2 (by omega) (BitVec.ofNat 32 c2) .EV_Exception (by rw [a2.1, a1.1]; exact ai) (by rw [a2.1, a1.1]; exact ag) (by rw [a2.1, a1.1]; exact at') (a2.2 (a1.2 aw)) (by rw [bk, cd2]; exact g2)) (fun _ u hu => ?_) (fun _ _ f => f.elim)
  obtain ⟨u1, u2, u3⟩ := hu
  have L : Like u ((u.set .vectoring_info 0#32).set .exception_depth (0 : Nat)) := ⟨rfl, fun r hr => by rw [other _ _ _ (not_kept (seen hr) _ rfl), other _ _ _ (not_kept (seen hr) _ rfl)]⟩
  refine ⟨?_, L.ours u2 (by rw [other _ _ _ (by decide), other _ _ _ (by decide)]; exact u2.known), ⟨by rw [same], by rw [other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide), u3 _ rfl, u3 _ rfl]; exact S2.calm⟩, fun r h1 h2 => ?_⟩
  · rw [L.rest _ rfl]; exact L.shows u2.plain.mode u1
  · have n1 : r ≠ .RF := by rintro rfl; cases h1
    rw [other _ _ _ (not_kept h2 _ rfl), other _ _ _ (not_kept h2 _ rfl), u3 _ h1, S2.rest _ h2 n1, vr _ (by rintro rfl; cases h1) (by rintro rfl; cases h1)]
    exact S.rest _ h2 n1
end Runs
