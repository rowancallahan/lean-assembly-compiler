-- SPDX-License-Identifier: GPL-2.0-only
import Begin
import Stop
/-! # A whole way into ring 3 and back
From the first instruction of `once` (way.S) to the end of its `save`, with any program in between, for as long as it likes. -/
set_option autoImplicit false
namespace Level
open Box.X64 (Choice kraken)
open Proven.Top X86K JT
section
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways} (F : Fits phys p w) {m : Mem}
theorem step_shut {t a e : Nat} {q r : Page} (h : word m (t + bits 21 9 a * 8) = e) (b0 : bit 0 e = true) (b7 : bit 7 e = true) (b1 : bit 1 e = false) (g : walk m 2 t a q = some r) : r.write = false := by
  rw [walk] at g; dsimp only at g; rw [show bits (12 + 9 * 1) 9 a = bits 21 9 a from rfl, h, b0, b7] at g
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Nat.le_refl, Nat.reduceLeDiff, and_true, or_true, ite_true, true_and] at g; have g := Option.some.inj g; subst g
  show (q.write && bit 1 e) = false; rw [b1, Bool.and_false]
theorem step_low {t a e : Nat} {q r : Page} (h : word m (t + bits 21 9 a * 8) = e) (b0 : bit 0 e = true) (b7 : bit 7 e = true) (b2 : bit 2 e = false) (g : walk m 2 t a q = some r) : r.user = false := by
  rw [walk] at g; dsimp only at g; rw [show bits (12 + 9 * 1) 9 a = bits 21 9 a from rfl, h, b0, b7] at g
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Nat.le_refl, Nat.reduceLeDiff, and_true, or_true, ite_true, true_and] at g; have g := Option.some.inj g; subst g
  show (q.user && bit 2 e) = false; rw [b2, Bool.and_false]
/-- the two areas that a program may write: 16 MiB for its output, and its memory to work -/
def Writable (p : Box.Places) (q : Nat) : Prop := (p.output ≤ q ∧ q < p.output + 16777216) ∨ (p.work ≤ q ∧ q < p.work + p.pages * 2097152)
include F in
/-- **what ring 3 may write through nano's tables, marks or not, lies in these two** -/
theorem tool_writes (T : Tables p m) {a : Nat} {r : Page} (h : translate m p.tables a = some r) (us : r.user = true) (wr : r.write = true) : Writable p r.place := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := F.places.aligned; obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := F.places.low; simp only [Nat.reduceMul] at a1 a2 a3 a4 a5
  have W := fun i hi => word_marks F T (i := i) hi; unfold Writable
  unfold translate at h; split at h
  case isFalse => cases h
  rename_i c; unfold canonical at c; rw [decide_eq_true_eq] at c; rw [show bits 12 40 p.tables * 4096 = p.tables by unfold bits; omega] at h
  have x4 : bits 39 9 a < 512 := Nat.mod_lt _ (by decide); have x3 : bits 30 9 a < 512 := Nat.mod_lt _ (by decide); have x2 : bits 21 9 a < 512 := Nat.mod_lt _ (by decide)
  have w4 := W (bits 39 9 a) (by omega); unfold Box.ent at w4; rw [if_pos x4] at w4
  by_cases k4 : bits 39 9 a = 0
  case neg => rw [if_neg k4] at w4; rw [step_none (l := 3) (t := p.tables) w4] at h; cases h
  rw [if_pos k4, marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w4; rw [step_table (l := 3) (t := p.tables) (A := p.tables + 4096) w4 (.inl rfl) (by omega) (by omega) (by decide)] at h
  have w3 := W (512 + bits 30 9 a) (by omega); rw [show p.tables + (512 + bits 30 9 a) * 8 = p.tables + 4096 + bits (12 + 9 * 2) 9 a * 8 by show _ = p.tables + 4096 + bits 30 9 a * 8; omega] at w3
  unfold Box.ent at w3; rw [if_neg (by omega), if_pos (by omega), show 512 + bits 30 9 a - 512 = bits 30 9 a by omega] at w3
  by_cases k2 : bits 30 9 a = 2
  · rw [if_pos k2, marks_add (by omega) (by decide) (by decide), show 7 ||| 0x60 = 103 by decide] at w3; rw [step_table (l := 2) (t := p.tables + 4096) (A := p.tables + 8192) w3 (.inl rfl) (by omega) (by omega) (by decide)] at h
    have w2 := W (1024 + bits 21 9 a) (by omega); rw [show p.tables + (1024 + bits 21 9 a) * 8 = p.tables + 8192 + bits 21 9 a * 8 by omega] at w2
    unfold Box.ent at w2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1024 + bits 21 9 a - 1024 = bits 21 9 a by omega] at w2
    have high : ∀ (A k : Nat), A % 2097152 = 0 → k < 4096 → k ≠ 0 → marks (A + (k + 2 ^ 63)) = A + (k ||| 0x60) + 2 ^ 63 := fun A k h1 h2 h3 => by
      rw [show A + (k + 2 ^ 63) = A + 2 ^ 63 + k by omega, marks_add (by omega) h2 h3]; omega
    have shut : ∀ {A e : Nat}, word m (p.tables + 8192 + bits 21 9 a * 8) = e → (e = A + 229 ∨ e = A + 229 + 2 ^ 63) → A % 2097152 = 0 → False := fun {A e} g1 g2 g3 => by
      have := step_shut (e := e) g1 (by unfold bit; rw [decide_eq_true_eq]; omega) (by unfold bit; rw [decide_eq_true_eq]; omega) (by unfold bit; rw [decide_eq_false_iff_not]; omega) h; rw [wr] at this; cases this
    by_cases j0 : bits 21 9 a = 0
    · rw [if_pos j0, marks_add (by omega) (by decide) (by decide)] at w2; exact (shut w2 (.inl rfl) a2).elim
    rw [if_neg j0] at w2
    by_cases j1 : bits 21 9 a = 8
    · rw [if_pos j1, high p.input 133 a3 (by decide) (by decide)] at w2; exact (shut w2 (.inr rfl) a3).elim
    rw [if_neg j1] at w2
    by_cases j2 : 16 ≤ bits 21 9 a ∧ bits 21 9 a < 24
    · rw [if_pos j2, high (p.output + (bits 21 9 a - 16) * 2097152) 135 (by omega) (by decide) (by decide)] at w2
      have := (step_page w2 (.inr rfl) (.inr (.inl rfl)) (by omega) (by omega) h).1; rw [this]; clear h w2 w3 w4 W; exact .inl (by omega)
    rw [if_neg j2] at w2
    by_cases j3 : 64 ≤ bits 21 9 a ∧ bits 21 9 a < 64 + p.pages
    · rw [if_pos j3, high (p.work + (bits 21 9 a - 64) * 2097152) 135 (by omega) (by decide) (by decide)] at w2
      have := (step_page w2 (.inr rfl) (.inr (.inl rfl)) (by omega) (by omega) h).1; rw [this]; clear h w2 w3 w4 W; exact .inr (by omega)
    rw [if_neg j3] at w2; rw [step_none (l := 1) (t := p.tables + 8192) w2] at h; cases h
  rw [if_neg k2] at w3
  by_cases k1 : bits 30 9 a = p.boss / 1073741824
  case neg => rw [if_neg k1] at w3; rw [step_none (l := 2) (t := p.tables + 4096) w3] at h; cases h
  rw [if_pos k1, marks_add (by omega) (by decide) (by decide), show 3 ||| 0x60 = 99 by decide] at w3; rw [step_table (l := 2) (t := p.tables + 4096) (A := p.tables + 12288) w3 (.inr rfl) (by omega) (by omega) (by decide)] at h
  have w2 := W (1536 + bits 21 9 a) (by omega); rw [show p.tables + (1536 + bits 21 9 a) * 8 = p.tables + 12288 + bits 21 9 a * 8 by omega] at w2
  unfold Box.ent at w2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show 1536 + bits 21 9 a - 1536 = bits 21 9 a by omega] at w2
  by_cases k0 : bits 21 9 a = p.boss / 2097152 % 512
  case neg => rw [if_neg k0] at w2; rw [step_none (l := 1) (t := p.tables + 12288) w2] at h; cases h
  rw [if_pos k0, marks_add (by omega) (by decide) (by decide), show 131 ||| 0x60 = 227 by decide] at w2
  have := step_low (e := p.boss + 227) w2 (by unfold bit; rw [decide_eq_true_eq]; omega) (by unfold bit; rw [decide_eq_true_eq]; omega) (by unfold bit; rw [decide_eq_false_iff_not]; omega) h; rw [us] at this; cases this
end
/-! ## The machine, our code and the program together -/
/-- the five numbers have 64 bits -/
def Wide (f : Frame) : Prop := (f.rip < 2 ^ 64) ∧ (f.cs < 2 ^ 64) ∧ (f.flags < 2 ^ 64) ∧ (f.rsp < 2 ^ 64) ∧ (f.ss < 2 ^ 64)
/-- **one step of the machine**: in ring 0 an instruction of way.S; in ring 3 any instruction of the program, or any trap that the tables let through: its own `int n`, or a fault or an interrupt, with a code where the processor gives one. Left out: an NMI or an error of the hardware while ring 0 runs (Stop.lean) -/
inductive Moves {X : Type _} (P : X → State MachineData → State MachineData) (base : Nat) : State MachineData → State MachineData → Prop
  | ours {s t} (c : Choice) : s.ring = 0 → step (ours' base) c s = some t → Moves P base s t
  | own {s} (x : X) : s.ring = 3 → Moves P base s (P x s)
  | trap {s t} (why : Cause) (n rip : Nat) (code : Option Nat) : s.ring = 3 → n < 256 → rip < 2 ^ 64 → (why = .asked → (rip = s.at'.rip + 2) ∧ (code = none)) → (why = .other → rip = s.at'.rip) → code.isSome = coded n → (∀ x, code = some x → x < 2 ^ 64) → trap s why n rip code = .goes t → Moves P base s t
/-- any number of steps -/
inductive Star {X : Type _} (P : X → State MachineData → State MachineData) (base : Nat) : State MachineData → State MachineData → Prop
  | here (s) : Star P base s s
  | more {s t u} : Moves P base s t → Star P base t u → Star P base s u
section
variable {X : Type _} {P : X → State MachineData → State MachineData} {base : Nat} {C : Code} {J Q : State MachineData → Prop} {s t e : State MachineData}
theorem steps_one (C : Code) (c : Nat → Choice) (s : State MachineData) : steps C c 1 s = step C (c 0) s := rfl
theorem comes_step (h : Comes C J s Q) : (J s) ∧ ((Q s) ∨ (∀ (c : Choice) (t : State MachineData), step C c s = some t → Comes C J t Q)) := by
  refine ⟨?_, (Classical.em (Q s)).imp id fun q c t e c' => ?_⟩
  · obtain ⟨_, _, _, _, k⟩ := h fun _ => zeros
    obtain ⟨u, h1, h2⟩ := k 0 (Nat.zero_le _); cases h1; exact h2
  · obtain ⟨n, u, h1, h2, h3⟩ := h fun i => if i = 0 then c else c' (i - 1)
    have front : ∀ (k : Nat), steps C (fun i => if i = 0 then c else c' (i - 1)) (1 + k) s = steps C c' k t := fun k => by
      rw [steps_front, steps_one]; simp only [if_true]; rw [e]; show steps C _ k t = _; congr 1; funext i; rw [if_neg (by omega), Nat.add_sub_cancel_left]
    match n with
    | 0 => cases h1; exact absurd h2 q
    | n + 1 => exact ⟨n, u, by rw [← front, Nat.add_comm]; exact h1, h2, fun j hj => by obtain ⟨v, g1, g2⟩ := h3 (1 + j) (by omega); exact ⟨v, by rw [← front]; exact g1, g2⟩⟩
/-- a run that ends where our code has no instruction goes through each state to which `Comes` leads -/
theorem follow (j0 : ∀ (t : State MachineData), J t → t.ring = 0) (r : Star P base s e) (last : ∀ (c : Choice), step (ours' base) c e = none) : Comes (ours' base) J s Q → ∃ (t : State MachineData), (J t) ∧ (Q t) ∧ (Star P base t e) := by
  induction r with
  | here s =>
    intro h; obtain ⟨j, q | _⟩ := comes_step h
    · exact ⟨s, j, q, .here s⟩
    · have c : Nat → Choice := fun _ => zeros
      obtain ⟨n, u, h1, h2, h3⟩ := h c; match n with
      | 0 => cases h1; exact ⟨_, j, h2, .here _⟩
      | n + 1 => obtain ⟨v, g, _⟩ := h3 1 (by omega); rw [steps_one, last] at g; cases g
  | more m r ih =>
    intro h; obtain ⟨j, q | k⟩ := comes_step h
    · exact ⟨_, j, q, .more m r⟩
    · have z := j0 _ j; cases m with
      | ours c _ e => exact ih last (k c _ e)
      | own x r3 => rw [z] at r3; cases r3
      | trap _ _ _ _ r3 => rw [z] at r3; cases r3
/-- and one that never leaves `J` ends in it -/
theorem stays (j0 : ∀ (t : State MachineData), J t → t.ring = 0) (r : Star P base s e) : (∀ (c : Nat → Choice) (k : Nat), ∃ u, (steps (ours' base) c k s = some u) ∧ (J u)) → J e := by
  induction r with
  | here s => intro h; obtain ⟨u, h1, h2⟩ := h (fun _ => zeros) 0; cases h1; exact h2
  | more m r ih =>
    intro h; obtain ⟨u, h1, h2⟩ := h (fun _ => zeros) 0; cases h1
    have z := j0 _ h2; cases m with
    | ours c _ e =>
      refine ih fun c' k => ?_
      obtain ⟨u, g1, g2⟩ := h (fun i => if i = 0 then c else c' (i - 1)) (1 + k)
      rw [steps_front, steps_one] at g1; simp only [if_true] at g1; rw [e] at g1
      refine ⟨u, ?_, g2⟩; rw [← g1]; show _ = steps _ _ k _; congr 1; funext i; rw [if_neg (by omega), Nat.add_sub_cancel_left]
    | own x r3 => rw [z] at r3; cases r3
    | trap _ _ _ _ r3 => rw [z] at r3; cases r3
/-- where our code has no instruction the run is over -/
theorem stuck (r : Star P base s e) (r0 : s.ring = 0) (last : ∀ (c : Choice), step (ours' base) c s = none) : e = s := by
  cases r with
  | here => rfl
  | more m _ => cases m with
    | ours c _ h => rw [last] at h; cases h
    | own _ h => rw [r0] at h; cases h
    | trap _ _ _ _ h => rw [r0] at h; cases h
/-- behind `save` way.S has no instruction -/
theorem behind_save (ip : s.at'.rip = base + 0x1017) (small : base + 0x1017 < 2 ^ 64) (c : Choice) : step (ours' base) c s = none := by
  have no : wayLines 0x1017 = none := by decide +kernel
  have f : ∀ (d : DataMem), (ours' base).fetch d (Int64.ofNat s.at'.rip) = none := fun d => by
    unfold Code.fetch; rw [ip, Int64.toBitVec_ofNat', show (BitVec.ofNat 64 (base + 0x1017) - BitVec.ofNat 64 (ours' base).base).toNat = 0x1017 by show (BitVec.ofNat 64 (base + 0x1017) - BitVec.ofNat 64 base).toNat = _; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega, show (ours' base).lines 0x1017 = none from no]
  have z : step0 (ours' base).fetch (c, false) s = none := by
    unfold step0 kraken; dsimp only; rw [show (shape.get s.at'.rip (s.at'.flags &&& free) s.at'.rsp s.others).2 = Int64.ofNat s.at'.rip from rfl, f]; rfl
  unfold step; rw [z, ip, show base + 0x1017 - (ours' base).base = 0x1017 by show base + 0x1017 - base = _; omega, show (ours' base).lines 0x1017 = none from no]; rfl
/-- the program alone: any number of its instructions, from `v` to `z` -/
inductive Three {X : Type _} (P : X → State MachineData → State MachineData) : State MachineData → State MachineData → Prop
  | here (v) : Three P v v
  | on {v z} (x : X) : Three P v z → Three P v (P x z)
variable {phys : Nat} {p : Box.Places} {w : Gat.Ways}
/-- a moment while the program runs that began with `v`: what has not changed -/
structure Inside (P : X → State MachineData → State MachineData) (phys : Nat) (p : Box.Places) (w : Gat.Ways) (v z : State MachineData) : Prop where
  three : Three P v z
  ring : z.ring = 3
  good : Good (ours phys p w) z
  ready : Ready (small w) (ours phys p w) z
  wide : Wide z.at'
  rights : z.rights = v.rights
  tables : Tables p z.mem
  cr3 : z.rights.cr3 = p.tables
  same : ∀ (q : Nat), ¬ Writable p q → z.mem q = v.mem q
theorem tables_keep {m m' : Mem} (T : Tables p m) (h : ∀ (q : Nat), p.tables ≤ q → q < p.tables + 16384 → m' q = m q) : Tables p m' := by
  obtain ⟨m0, L, g⟩ := T; exact ⟨m0, L, fun i hi => (word_congr fun j hj => h _ (by omega) (by omega)).trans (g i hi)⟩
theorem Inside.on (F : Fits phys p w) (room : w.stubs + 0x1200 ≤ p.boss + 2097152) (k : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {v z : State MachineData} (I : Inside P phys p w v z) (x : X) : Inside P phys p w v (P x z) := by
  have w0 := F.places.output; have w1 := F.places.work; obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := F.inside; unfold Box.Apart at w0 w1; simp only [Nat.reduceMul] at w0 w1
  have same : ∀ (q : Nat), ¬ Writable p q → (P x z).mem q = z.mem q := fun q no => k.writes x z I.ring q fun ⟨a, ⟨g, h1, h2, h3⟩, g', h1', e⟩ => by
    cases h1.symm.trans h1'; rw [I.cr3] at h1; exact no (e ▸ tool_writes F I.tables h1 h2 h3)
  obtain ⟨G, tr⟩ := I.good.own k I.ring x; have R := I.ready
  refine ⟨.on x I.three, k.ring x z I.ring, G, ⟨by rw [funext tr]; exact R.ident, R.tables, R.code.keep fun q h1 h2 => same q ?_, R.stack, R.apart⟩, wide x z I.ring I.wide, (k.rights x z I.ring).trans I.rights, tables_keep I.tables fun q h1 h2 => same q ?_, by rw [k.rights x z I.ring]; exact I.cr3, fun q no => (same q no).trans (I.same q no)⟩
  · have h1 : w.stubs ≤ q := h1; have h2 : q < w.stubs + 0x1200 := h2; have h3 := R.code.room; unfold Writable; omega
  · unfold Writable; omega
/-- **how it ends**: some instructions of the program after `v`, at `z`, trap `n` came; `save` has put its registers on the stack; no other byte has changed but those that the program may write. 176 bytes of our stack are the only ones that we write -/
structure Back (P : X → State MachineData → State MachineData) (phys : Nat) (p : Box.Places) (w : Gat.Ways) (v e : State MachineData) (z : State MachineData) (n rip : Nat) (code : Option Nat) : Prop where
  three : Three P v z
  number : (n < 256) ∧ (stops n = false)
  stopped : Stopped w.stack e.mem { z.at' with rip := rip } (rg z.others) n code
  wide : e.others.zmms = z.others.zmms
  rights : e.rights = v.rights
  same : ∀ (q : Nat), ¬ Writable p q → (q < w.stack - 176 ∨ w.stack ≤ q) → e.mem q = v.mem q
theorem Inside.ends (F : Fits phys p w) (room : w.stubs + 0x1200 ≤ p.boss + 2097152) (k : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {v z e : State MachineData} (r : Star P w.stubs z e) (r0 : e.ring = 0) (ip : e.at'.rip = w.stubs + 0x1017) :
    Inside P phys p w v z → ∃ (z : State MachineData) (n rip : Nat) (code : Option Nat), Back P phys p w v e z n rip code := by
  induction r with
  | here z => intro I; have := I.ring; rw [r0] at this; cases this
  | more m r ih =>
    intro I; cases m with
    | ours c h => rw [I.ring] at h; cases h
    | own x _ => exact ih r0 ip (I.on F room k wide x)
    | trap why n rip code _ hn hr _ _ hc hx h =>
      have sm : w.stubs + 0x2000 < 2 ^ 63 := I.ready.code.room
      have last := behind_save (base := w.stubs) ip (by omega)
      cases st : stops n with
      | true =>
        exfalso
        have as : why = .other := by
          cases why with
          | other => rfl
          | asked =>
            have : n ≠ 128 := fun e => by subst e; exact absurd st (by decide)
            by_cases rc : code = none
            · subst rc; rw [trap_refused I.good I.ring rip hn this] at h; cases h
            · rename_i a _; exact absurd (a rfl).2 rc
        subst as; obtain ⟨t, t1, t2, _⟩ := stop_outside I.ready I.good I.ring (n := n) (rip := rip) (code := code) st
        cases h.symm.trans t1
        obtain ⟨j1, _⟩ := stays (J := fun u => (u.at'.rip = w.stubs + 16 * n ∨ u.at'.rip = w.stubs + 16 * n + 1) ∧ (u.ring = 0)) (fun _ h => h.2) r fun c k => by obtain ⟨u, g1, g2, g3, _⟩ := t2 c k; exact ⟨u, g1, g2, g3⟩
        rw [ip] at j1; have := stops_lt st; omega
      | false =>
        have wd := I.wide
        obtain ⟨u, _, ⟨Mu, S, ur, _, _, g1, g2, _, g3⟩, r'⟩ := follow (fun _ M => M.ring) r last (up_way I.ready I.good I.ring hn st hc h ⟨hr, wd.2.1, wd.2.2.1, wd.2.2.2.1, wd.2.2.2.2, hx⟩)
        cases stuck r' Mu.ring (behind_save (base := w.stubs) ur (by omega)); exact ⟨_, n, rip, code, I.three, ⟨hn, st⟩, S, g1, g2.trans I.rights, fun q no hq => (g3 q hq).trans (I.same q no)⟩
/-- **a whole way into ring 3 and back.** From `s`, where around.S has just jumped to `once`, to `e`, behind `save`, whatever the program is and however long it runs: it has begun (`v`) with the registers that lay on the stack; then only its own instructions ran; and then `Back`. `s` and `v`: no byte differs but the marks in the page tables of the program and in our segments -/
theorem ride (F : Fits phys p w) {x : Nat} (Pl : Placed p w x) {s : State MachineData} (Fw : Firmware phys (early p w x) s) (L : Laid p w x s.mem) (ip : s.at'.rip = w.stubs + 0x108F)
    (di : (rg s.others 7).toNat = p.tables) (si : (rg s.others 6).toNat = w.gdt) (bx : (rg s.others 3).toNat = x) (r13 : (rg s.others 13).toNat = w.stack - 176) (r14 : (rg s.others 14).toNat ∈ cr4s) (sp : (w.stack - 176 ≤ s.at'.rsp) ∧ (s.at'.rsp ≤ w.stack - 40) ∧ ((w.stack - 40 - s.at'.rsp) % 8 = 0))
    {f : Frame} {regs : Nat → UInt64} {n : Nat} {code : Option Nat} (St : Stopped w.stack s.mem f regs n code) (hc : f.cs = 0x23) (hs : f.ss = 0x1B) (hp : plain f = true) (hf : loaded f.flags = f.flags) (fw : Wide f)
    (k : Own P) (wide : ∀ (x : X) (s : State MachineData), s.ring = 3 → Wide s.at' → Wide (P x s).at') {e : State MachineData} (r : Star P w.stubs s e) (r0 : e.ring = 0) (end' : e.at'.rip = w.stubs + 0x1017) :
    ∃ (v z : State MachineData) (n rip : Nat) (code : Option Nat), (v.at' = f) ∧ (v.ring = 3) ∧ (∀ (i : Nat), i < 16 → i ≠ 4 → rg v.others i = regs i) ∧ (v.others.zmms = s.others.zmms) ∧ (v.rights = once4 p w phys (rg s.others 14).toNat) ∧
      (∀ (q : Nat), (q < p.tables ∨ p.tables + 16384 ≤ q) → (q < w.gdt + 8 ∨ w.gdt + 48 ≤ q) → v.mem q = s.mem q) ∧ (Tables p v.mem) ∧ (Gates w v.mem) ∧ (Back P phys p w v e z n rip code) := by
  have room := Pl.room.1; have low := F.places.low.2.1; have last := behind_save (base := w.stubs) end' (by omega)
  obtain ⟨u, u0, ⟨v, g1, g2, g3, g4, _, g5, g6, g7, g8, g9, g10, g11⟩, r'⟩ := follow (fun _ h => h) r last (start_way F Pl Fw L ip di si bx r13 r14 sp St hc hs hp hf)
  have rv : Star P w.stubs v e := by
    cases r' with
    | here => have := g1 zeros; rw [last] at this; cases this
    | more m r'' => cases m with
      | ours c _ h => cases h.symm.trans (g1 c); exact r''
      | own _ h => rw [show _ = 0 from u0] at h; cases h
      | trap _ _ _ _ h => rw [show _ = 0 from u0] at h; cases h
  have I : Inside P phys p w v v := ⟨.here v, g3, g6, g7, g2 ▸ fw, rfl, g9, by rw [g11]; rfl, fun _ _ => rfl⟩
  obtain ⟨z, n, rip, code, B⟩ := I.ends F room k wide rv r0 end'
  exact ⟨v, z, n, rip, code, g2, g3, g4, g5, g11, g8, g9, g10, B⟩
end
end Level
