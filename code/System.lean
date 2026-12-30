-- SPDX-License-Identifier: GPL-2.0-only
import Calls86
import Ready
/-! # The whole: Kraken's x86-64 with the bytes of the base and of the programs, and the firmware behind the gate -/
namespace Bytes
set_option autoImplicit false
open Proven.Top X86K Code Asm Base
/-- the processor with its memory; the screen; the screen as it was at each wait for a key, the newest first -/
structure Real where
  cpu : X86KState
  screen : Asm.Screen
  seen : List Asm.Screen
def waits (F : Firm) (s : X86KState) : Prop := rg s.core.data 0 = F.fn 96
instance (F s) : Decidable (waits F s) := inferInstanceAs (Decidable (_ = _))
/-- **the gate is assumed, not proved**: a jump to it comes back to the address in register 15; the code and the memory that is there stay there; and what it does to the memory, the registers and the screen is `Reply` -/
structure Gate (F : Firm) (s : X86KState) (a : Asm.Screen) (t : List Asm.Screen) (s' : X86KState) (a' : Asm.Screen) : Prop where
  back : UInt64.ofBitVec s'.core.pc.toBitVec = rg s.core.data 15
  code : s'.code = s.code
  there : ∀ x : BitVec 64, (s'.core.data.dmem[x]?).isSome = (s.core.data.dmem[x]?).isSome
  reply : Reply F (cpuOf s) a (if waits F s then a :: t else t).length (cpuOf s') a'
/-- one step: an instruction, or a call of the firmware -/
inductive Next (F : Firm) : Real → Real → Prop
  | instr {s s' a t} : x86K.step s = some s' → Next F ⟨s, a, t⟩ ⟨s', a, t⟩
  | gate {s a t s' a'} : UInt64.ofBitVec s.core.pc.toBitVec = F.gate → Gate F s a t s' a' → Next F ⟨s, a, t⟩ ⟨s', a', if waits F s then a :: t else t⟩
inductive Steps (F : Firm) : Nat → Real → Real → Prop
  | none {r} : Steps F 0 r r
  | more {n r r1 r2} : Next F r r1 → Steps F n r1 r2 → Steps F (n + 1) r r2
/-- it does nothing that it must not: Kraken has a next step (it has none for an access to memory that is not there, or a fault), or it is at the gate and asks the firmware for one of the things in `Asks` -/
def Alive (F : Firm) (r : Real) : Prop := (∃ s', x86K.step r.cpu = some s') ∨ UInt64.ofBitVec r.cpu.core.pc.toBitVec = F.gate ∧ Asks F (cpuOf r.cpu)
/-- `Leads` for the real machine -/
inductive Goes (F : Firm) (Good : List Asm.Screen → Prop) (Q : Real → Prop) : Real → Prop
  | here {r} : Q r → Goes F Good Q r
  | instr {s s' a t} : x86K.step s = some s' → Goes F Good Q ⟨s', a, t⟩ → Goes F Good Q ⟨s, a, t⟩
  | gate {s a t} : UInt64.ofBitVec s.core.pc.toBitVec = F.gate → (waits F s → Good (a :: t)) → Asks F (cpuOf s) → (∀ s' a', Gate F s a t s' a' → Goes F Good Q ⟨s', a', if waits F s then a :: t else t⟩) → Goes F Good Q ⟨s, a, t⟩
variable {F : Firm} {P : Progs} {src : Nat → List UInt8} {comp : Nat → Alloc.CompiledA} {Good : List Asm.Screen → Prop} {C : UInt64 → Option UInt8}
theorem runs_code {s s' : x86K.State} (e : Runs x86K s s') : s'.code = s.code := by
  obtain ⟨_, _, _, h, _⟩ := (Part.Of.runs (rest := fun _ => none) (S := s) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ => by simp⟩ e); exact h
theorem moved {s s' : X86KState} (R : Room s) (e : s'.code = s.code) (e2 : s'.core.data = s.core.data) : Room s' := ⟨fun x hx i hi => by rw [e]; exact R.base x hx i hi, by rw [e2]; exact R.own⟩
theorem Goes.runs {Q s s' a t} (e : Runs x86K s s') (g : Goes F Good Q ⟨s', a, t⟩) : Goes F Good Q ⟨s, a, t⟩ := by
  induction e with
  | stop => exact g
  | step e _ ih => exact .instr e (ih g)
theorem asks_same {c d : Cpu} (r : ∀ i < 16, c.reg i = d.reg i) (m : c.mem = d.mem) (h : Asks F c) : Asks F d := by
  have r0 := r 0 (by decide); have r1 := r 1 (by decide); have r2 := r 2 (by decide); have r8 := r 8 (by decide); have r9 := r 9 (by decide); have r10 := r 10 (by decide)
  cases h with
  | look a n h1 h2 h3 h4 h5 => rw [r0] at h1; rw [r1] at h2; rw [r8] at h3; rw [r2] at h4; exact .look a n h1 h2 h3 h4 h5
  | draw x a n h1 h2 h3 h4 h5 h6 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; exact .draw x a n h1 h2 h3 h4 h5 h6
  | dog h1 h2 h3 h4 h5 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [r8] at h4; rw [r9] at h5; exact .dog h1 h2 h3 h4 h5
  | devs a b h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [m] at h4; rw [r8] at h5; rw [r9] at h6; rw [r10] at h7; exact .devs a b h1 h2 h3 h4 h5 h6 h7 h8 h9 h0
  | open' i a h1 h2 h3 h4 h5 h6 h7 => rw [r0] at h1; rw [r1] at h3; rw [r2] at h4; rw [m] at h5; rw [r8] at h6; exact .open' i a h1 h2 h3 h4 h5 h6 h7
  | shows a h1 h2 h3 h4 h5 h6 => rw [r0] at h1; rw [r1] at h2; rw [m] at h3; rw [r2] at h4; rw [r8] at h5; exact .shows a h1 h2 h3 h4 h5 h6
  | read i n a h1 h2 h3 h4 h5 h6 h7 h8 => rw [r0] at h2; rw [r1] at h3; rw [r2] at h4; rw [r9] at h5; rw [r10] at h7; exact .read i n a h1 h2 h3 h4 h5 h6 h7 h8
  | wait a b h1 h2 h3 h4 h5 h6 h7 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; rw [m] at h5; rw [r8] at h6; exact .wait a b h1 h2 h3 h4 h5 h6 h7
  | key a h1 h2 h3 h4 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; exact .key a h1 h2 h3 h4
  | say h1 h2 h3 => rw [r0] at h1; rw [r1] at h2; rw [r2] at h3; exact .say h1 h2 h3
/-- what the firmware answers depends on the registers and the memory only -/
theorem reply_same {c d : Cpu} {a k c' a'} (r : ∀ i < 16, c.reg i = d.reg i) (m : c.mem = d.mem) (h : Reply F c a k c' a') : Reply F d a k c' a' := by
  have r0 := r 0 (by decide); have r1 := r 1 (by decide); have r2 := r 2 (by decide); have r8 := r 8 (by decide); have r9 := r 9 (by decide); have r10 := r 10 (by decide)
  have q := fun y => asks_same (F := F) (fun i h => (r i h).symm) m.symm y
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [r0, r1, r2, r8, m] at h1; simp only [r0, r1, r2, r8, r9, r10, m] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun y z => h10 y (q z)⟩
/-- the state `r` of the machine is the world `w` of the abstract one -/
structure Alike (C : UInt64 → Option UInt8) (r : Real) (w : World) : Prop where
  is : Is r.cpu w.code w.cpu
  code : r.cpu.code = C
  screen : r.screen = w.screen
  seen : r.seen = w.seen
/-- **what is proved of the abstract machine is so of Kraken's** -/
theorem carry (hP : Programs P src comp C) {Q w} (L : Leads F P Good Q w) : ∀ s, Is s w.code w.cpu → s.code = C → Goes F Good (fun r => ∃ w', Q w' ∧ Alike C r w') ⟨s, w.screen, w.seen⟩ := by
  induction L with
  | here q => exact fun s h e => .here ⟨_, q, h, e, rfl, rfl⟩
  | through e _ ih =>
    intro s h hc; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this
    exact .runs e1 (ih s' e2 ((runs_code e1).trans hc))
  | goes e pl _ ih =>
    intro s h hc; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this pl
    exact .runs e1 (ih s' e2 ((runs_code e1).trans hc))
  | far e _ ih =>
    intro s h hc; have := exec_ok _ _ h; rw [e] at this; obtain ⟨s', e1, e2⟩ := this
    exact .runs e1 (ih s' e2 ((runs_code e1).trans hc))
  | back e pl _ ih =>
    intro s h hc; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    have I := land R pl (e4.trans e)
    exact .instr e1 (ih s' ⟨R, I.code, fun k hk => by rw [e3]; exact h.regs k hk, by unfold memOf; rw [e3]; exact h.mem, by unfold Flags; rw [e3]; exact h.flags⟩ (e2.trans hc))
  | @gate l c a t r n e e15 pl good q _ ih =>
    intro s h hc; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    have rs : ∀ k < 16, rg s'.core.data k = c.reg k := fun k hk => by rw [e3]; exact h.regs k hk
    have ms : memOf s' = c.mem := by unfold memOf; rw [e3]; exact h.mem
    have w0 : waits F s' ↔ c.reg 0 = F.fn 96 := by unfold waits; rw [rs 0 (by decide)]
    refine .instr e1 (.gate (e4.trans e) (fun q => good (w0.1 q)) (asks_same (fun k hk => (rs k hk).symm) ms.symm q) fun s2 a2 G => ?_)
    have R2 : Room s2 := ⟨fun x hx i hi => by rw [G.code]; exact R.base x hx i hi, fun x hx => by rw [G.there]; exact R.own x hx⟩
    have rp := G.reply; simp only [w0] at rp ⊢
    exact ih (cpuOf s2) a2 (reply_same rs ms rp) s2 (land R2 pl (G.back.trans ((rs 15 (by decide)).trans e15))) (G.code.trans (e2.trans hc))
  | @run l c a t r n o k hk e hn e7 e6 e2' e4' e8 ho e15 _ ih =>
    intro s h hc; obtain ⟨s', e1, e2, e3, e4⟩ := far_ok h
    have R : Room s' := moved h.room e2 e3
    obtain ⟨s2, g1, g2, g3, g4⟩ := called R (by rw [e2, hc]; exact hP) hk (c := c) (fun k hk => by rw [e3]; exact h.regs k hk) (by unfold memOf; rw [e3]; exact h.mem) (e4.trans e) ⟨hn, e7, e6, e2', e4', e8, ho, e15⟩
    exact .instr e1 (.runs g1 (ih (cpuOf s2) g4 s2 g3 (g2.trans (e2.trans hc))))
/-! ## Every run -/
/-- where no code is, Kraken stops -/
theorem no_step {s : X86KState} (h : s.code (UInt64.ofBitVec s.core.pc.toBitVec) = none) : x86K.step s = none := by
  show x86KStep s = none
  have : x86Fetch s.code (UInt64.ofBitVec s.core.pc.toBitVec) = [] := by unfold x86Fetch; rw [show List.range 16 = 0 :: List.range' 1 15 from rfl, List.map_cons, show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero, h]; rfl
  unfold x86KStep; dsimp only; rw [this]; rfl
/-- any run of `n` steps stays good all the way, or passes through a state in `Q` with at most `n` steps left -/
theorem Goes.steps {Q r} (nc : C F.gate = none) (g : Goes F Good Q r) : r.cpu.code = C → Good r.seen → ∀ {n r'}, Steps F n r r' → (Good r'.seen ∧ Alive F r') ∨ ∃ m r1, m ≤ n ∧ Q r1 ∧ Steps F m r1 r' ∧ r1.cpu.code = C ∧ Good r1.seen := by
  induction g with
  | here q => exact fun hc hg n r' S => .inr ⟨n, _, Nat.le_refl _, q, S, hc, hg⟩
  | @instr s s' a t e _ ih =>
    intro hc hg n r' S; cases S with
    | none => exact .inl ⟨hg, .inl ⟨_, e⟩⟩
    | more N S =>
      cases N with
      | instr e' =>
        cases e.symm.trans e'
        rcases ih ((runs_code (runs_one e)).trans hc) hg S with q | ⟨m, r1, h1, q⟩; exact .inl q; exact .inr ⟨m, r1, by omega, q⟩
      | gate e' _ => have := no_step (s := s) (by rw [e']; simp only at hc; rw [hc]; exact nc); rw [this] at e; cases e
  | @gate s a t e good q _ ih =>
    intro hc hg n r' S; cases S with
    | none => exact .inl ⟨hg, .inr ⟨e, q⟩⟩
    | more N S =>
      cases N with
      | instr e' => have := no_step (s := s) (by rw [e]; simp only at hc; rw [hc]; exact nc); rw [this] at e'; cases e'
      | gate _ G =>
        have g2 : Good (if waits F s then a :: t else t) := by split; exact good ‹_›; exact hg
        rcases ih _ _ G (G.code.trans hc) g2 S with q | ⟨m, r1, h1, q⟩; exact .inl q; exact .inr ⟨m, r1, by omega, q⟩
theorem Goes.but {Q Q' : Real → Prop} {r} (g : Goes F Good Q r) (h : ∀ r, Q r → Q' r) : Goes F Good Q' r := by
  induction g with
  | here q => exact .here (h _ q)
  | instr e _ ih => exact .instr e ih
  | gate e good q _ ih => exact .gate e good q ih
theorem Steps.seen {n a b} (S : Steps F n a b) : a.seen.length ≤ b.seen.length := by
  induction S with
  | none => exact Nat.le_refl _
  | more x _ ih => refine Nat.le_trans ?_ ih; cases x with
    | instr => exact Nat.le_refl _
    | gate => dsimp only; split; exact Nat.le_succ _; exact Nat.le_refl _
/-- what will come from the first state of a run will come from the last one too, if it has not come yet -/
theorem Goes.after {m r} (nc : C F.gate = none) (g : Goes F Good (fun r => r.seen.length = m) r) : r.cpu.code = C → ∀ {n r'}, Steps F n r r' → r'.seen.length < m → Goes F Good (fun r => r.seen.length = m) r' := by
  induction g with
  | here q => intro _ n r' S h; have := S.seen; omega
  | @instr s s' a t e g ih =>
    intro hc n r' S h; cases S with
    | none => exact .instr e g
    | more N S => cases N with
      | instr e' => cases e.symm.trans e'; exact ih ((runs_code (runs_one e)).trans hc) S h
      | gate e' _ => have := no_step (s := s) (by rw [e']; simp only at hc; rw [hc]; exact nc); rw [this] at e; cases e
  | @gate s a t e good q g ih =>
    intro hc n r' S h; cases S with
    | none => exact .gate e good q g
    | more N S => cases N with
      | instr e' => have := no_step (s := s) (by rw [e]; simp only at hc; rw [hc]; exact nc); rw [this] at e'; cases e'
      | gate _ G => exact ih _ _ G (G.code.trans hc) S h
/-- the first instruction of the loop, alone -/
theorem first_num {s : X86KState} {l c d n} (h : Is s (.num d n :: l) c) : ∃ s', x86K.step s = some s' ∧ Is s' l (c.set d (UInt64.ofNat n)) := by
  obtain ⟨p, hp, hf, ok, pre, q⟩ := h.fetch; simp only [fine, decide_eq_true_eq] at ok
  obtain ⟨s', e, sm, r⟩ := i_num s d n ok.1 ok.2 hf; exact ⟨s', e, h.sets hp sm q r⟩
/-- after a STOP: a jump to itself -/
theorem rests {s : X86KState} {c} (h : Is s (Asm.behind 215) c) : ∃ s', x86K.step s = some s' ∧ Is s' (Asm.behind 215) c := by
  rw [show Asm.behind 215 = .jmp 215 :: (Asm.behind 215).tail by decide +kernel] at h
  rcases one h (fun r e => by cases e) with ⟨c', e, _⟩ | e | ⟨n, e, k⟩
  · cases e []
  · cases e []
  · cases e []; exact k (by decide +kernel)
theorem from_rest (nc : C F.gate = none) : ∀ (n : Nat) (r r' : Real) (c : Cpu), Is r.cpu (Asm.behind 215) c → r.cpu.code = C → Good r.seen → Steps F n r r' → Good r'.seen ∧ Alive F r' := by
  intro n; induction n with
  | zero => intro r r' c h1 h2 V st; cases st; obtain ⟨s1, f1, _⟩ := rests h1; exact ⟨V, .inl ⟨_, f1⟩⟩
  | succ n ih =>
    intro r r' c h1 h2 V st; obtain ⟨s1, f1, f2⟩ := rests h1
    cases st with | more N st => cases N with
      | @instr _ _ x y e' => cases f1.symm.trans e'; exact ih ⟨s1, x, y⟩ _ c f2 ((runs_code (runs_one f1)).trans h2) V st
      | @gate s _ _ _ _ e' _ => have := no_step (s := s) (by rw [e']; simp only at h2; rw [h2]; exact nc); rw [this] at f1; cases f1
/-- **from STOP nothing comes** -/
theorem stop_ends {m r} (nc : C F.gate = none) (g : Goes F Good (fun r => r.seen.length = m) r) : ∀ c, Is r.cpu (Asm.behind 215) c → r.cpu.code = C → r.seen.length = m := by
  induction g with
  | here q => exact fun _ _ _ => q
  | instr e _ ih => intro c h hc; obtain ⟨s1, f1, f2⟩ := rests h; cases f1.symm.trans e; exact ih c f2 ((runs_code (runs_one e)).trans hc)
  | @gate s a t e _ _ _ _ => intro c h hc; obtain ⟨s1, f1, _⟩ := rests h; have := no_step (s := s) (by rw [e]; simp only at hc; rw [hc]; exact nc); rw [this] at f1; cases f1
/-- each picture that was on the screen when the machine waited for a key is the right one: what `shown` says of the disk and the keys before it (`Asm.Right`) -/
abbrev Good' (F : Firm) (P : Progs) (S : Display) (devs : List Device) : List Asm.Screen → Prop := Asm.Right F S (theDisk (outside F P) (machine (outside F P) devs))
theorem from_loop {S : Display} {devs : List Device} {w0 : Mem} (A : F.Apart) (R : Ours (outside F P)) (B : Booted (outside F P) S devs w0) (e1 : S.high = F.high) (e2 : S.step = F.step) (hP : Programs P src comp C) (nc : C F.gate = none) : ∀ (n N : Nat) (r r' : Real), N + n < 2 ^ 55 →
    (∃ w, (Live F P w0 N w ∨ w.code = Asm.behind 215) ∧ Alike C r w) → Good' F P S devs r.seen → Steps F n r r' → Good' F P S devs r'.seen ∧ Alive F r' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro N r r' hN ⟨w, hw, h1, h2, h3, h4⟩ V st
    obtain ⟨s, a, t⟩ := r; simp only at h1 h2 h3 h4; subst h3; subst h4
    -- the first step, which is an instruction
    have go : ∀ s1, x86K.step s = some s1 → (∀ m, m + 1 = n → Steps F m ⟨s1, w.screen, w.seen⟩ r' → Good' F P S devs r'.seen ∧ Alive F r') → Good' F P S devs r'.seen ∧ Alive F r' := by
      intro s1 e k; cases st with
      | none => exact ⟨V, .inl ⟨_, e⟩⟩
      | more N st => cases N with
        | instr e' => cases e.symm.trans e'; exact k _ rfl st
        | gate e' _ => have := no_step (s := s) (by rw [e', h2]; exact nc); rw [this] at e; cases e
    rcases hw with L | D
    · rw [L.code, loop_first] at h1; obtain ⟨s1, f1, f2⟩ := first_num h1
      have hc : s1.code = C := (runs_code (runs_one f1)).trans h2
      refine go s1 f1 fun m hm st => ?_
      have T := turn A R B e1 e2 (by omega) L V
      rcases (carry hP T s1 f2 hc).steps nc hc V st with q | ⟨k, r1, hk, ⟨w', ⟨q1, q2⟩, al⟩, st', _, g⟩
      · exact q
      · exact ih k (by omega) (N + 1) r1 r' (by omega) ⟨w', q1, al⟩ g st'
    · rw [D] at h1; exact from_rest nc n _ r' _ h1 h2 V st
/-- **the texts `src k` mean our functions**: what a program gives, if it gives anything, is what our Lean function says. For each program this is the theorem `gives` that code/x86.sh makes from nano's proof of its text. With a `'` is the theorem `answers`: when it does not give up -/
structure Meant (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) : Prop where
  step : ∀ x l, semOf (src 0) (comp 0) x = some l → l = Step.m x
  cat : ∀ x l, semOf (src 1) (comp 1) x = some l → l = Tool.cat.m x
  echo : ∀ x l, semOf (src 2) (comp 2) x = some l → l = Tool.echo.m x
  grep : ∀ x l, semOf (src 3) (comp 3) x = some l → l = Tool.grep.m x
  head : ∀ x l, semOf (src 4) (comp 4) x = some l → l = Tool.head.m x
  sort : ∀ x l, semOf (src 5) (comp 5) x = some l → l = Tool.sort.m x
  wc : ∀ x l, semOf (src 6) (comp 6) x = some l → l = Tool.wc.m x
  tail : ∀ x l, semOf (src 7) (comp 7) x = some l → l = Tool.tail.m x
  fat : ∀ x l, semOf (src 8) (comp 8) x = some l → l = Fat.m x
  pixels : ∀ x l, semOf (src 9) (comp 9) x = some l → l = Pixels.m x
  dir : ∀ x l, semOf (src 10) (comp 10) x = some l → l = Dir.m x
  path : ∀ x l, semOf (src 11) (comp 11) x = some l → l = Path.m x
  list : ∀ x l, semOf (src 12) (comp 12) x = some l → l = Entries.m x
  once : ∀ x l, semOf (src 13) (comp 13) x = some l → l = Once.m x
  tree : ∀ x l, semOf (src 14) (comp 14) x = some l → l = Tree.m x
  drive : ∀ x l, semOf (src 15) (comp 15) x = some l → l = Drive.m x
  swap : ∀ x l, semOf (src 16) (comp 16) x = some l → l = Swap.m x
  hex : ∀ x l, semOf (src 17) (comp 17) x = some l → l = Tool.hex.m x
  sha256sum : ∀ x l, semOf (src 18) (comp 18) x = some l → l = Tool.sha256sum.m x
  strings : ∀ x l, semOf (src 19) (comp 19) x = some l → l = Tool.strings.m x
  cmp : ∀ x l, semOf (src 20) (comp 20) x = some l → l = Tool.cmp.m x
  du : ∀ x l, semOf (src 21) (comp 21) x = some l → l = Tool.du.m x
  help : ∀ x l, semOf (src 22) (comp 22) x = some l → l = Tool.help.m x
  cat' : Answers (src 1) (comp 1) Tool.cat.m
  echo' : Answers (src 2) (comp 2) Tool.echo.m
  grep' : Answers (src 3) (comp 3) Tool.grep.m
  head' : Answers (src 4) (comp 4) Tool.head.m
  wc' : Answers (src 6) (comp 6) Tool.wc.m
  tail' : Answers (src 7) (comp 7) Tool.tail.m
  hex' : Answers (src 17) (comp 17) Tool.hex.m
  sha256sum' : Answers (src 18) (comp 18) Tool.sha256sum.m
  strings' : Answers (src 19) (comp 19) Tool.strings.m
  cmp' : Answers (src 20) (comp 20) Tool.cmp.m
  du' : Answers (src 21) (comp 21) Tool.du.m
  help' : Answers (src 22) (comp 22) Tool.help.m
  sort' : AnswersFew (src 5) (comp 5) Tool.sort.m
  step' : Answers (src 0) (comp 0) Step.m
  pixels' : Answers (src 9) (comp 9) Pixels.m
  fat' : AnswersIf (src 8) (comp 8) fun _ => True
  dir' : AnswersIf (src 10) (comp 10) fun _ => True
  path' : AnswersIf (src 11) (comp 11) fun x => x.length ≤ 2 ^ 17
  once' : AnswersIf (src 13) (comp 13) fun _ => True
  drive' : AnswersIf (src 15) (comp 15) fun _ => True
  swap' : AnswersIf (src 16) (comp 16) fun _ => True
  list' : AnswersIf (src 12) (comp 12) fun _ => True
  tree' : AnswersIf (src 14) (comp 14) fun x => (rd x 3 * 65536 + rd x 4 * 256 + rd x 5).toNat ≤ 500000
theorem ours {code} (hP : Programs P src comp code) (M : Meant src comp) : Ours (outside F P) := by
  have e : ∀ k < 23, ∀ x, (outside F P).program k x = semOf (src k) (comp k) x := fun k h x => by show P.sem k x = _; rw [hP.sem k h]
  refine ⟨fun x hx => by
      rw [e 15 (by decide)]; cases h : semOf (src 15) (comp 15) x with
      | none => exact absurd h (M.drive' (hP.made 15 (by decide)) x hx trivial)
      | some l => rw [M.drive x l h], fun k x l h => ?_, fun x l h => M.step x l (by rw [← e 0 (by decide)]; exact h), fun x l h => M.fat x l (by rw [← e 8 (by decide)]; exact h), fun x l h => M.pixels x l (by rw [← e 9 (by decide)]; exact h), fun x l h => M.dir x l (by rw [← e 10 (by decide)]; exact h),
    fun x l h => M.path x l (by rw [← e 11 (by decide)]; exact h), fun x l h => M.list x l (by rw [← e 12 (by decide)]; exact h), fun x l h => M.once x l (by rw [← e 13 (by decide)]; exact h), fun x l h => M.tree x l (by rw [← e 14 (by decide)]; exact h), fun x l h => M.swap x l (by rw [← e 16 (by decide)]; exact h),
    fun x hx ho => by rw [e 0 (by decide)]; exact M.step' (hP.made 0 (by decide)) x hx ho, fun x hx ho => by rw [e 9 (by decide)]; exact M.pixels' (hP.made 9 (by decide)) x hx ho, fun x hx => by rw [e 16 (by decide)]; exact M.swap' (hP.made 16 (by decide)) x hx trivial,
    fun x hx => by rw [e 8 (by decide)]; exact M.fat' (hP.made 8 (by decide)) x hx trivial, fun x hx => by rw [e 10 (by decide)]; exact M.dir' (hP.made 10 (by decide)) x hx trivial, fun x hx => by rw [e 11 (by decide)]; exact M.path' (hP.made 11 (by decide)) x (Nat.le_trans hx (by decide)) hx, fun x hx => by rw [e 13 (by decide)]; exact M.once' (hP.made 13 (by decide)) x hx trivial,
    fun x hx => by rw [e 12 (by decide)]; exact M.list' (hP.made 12 (by decide)) x hx trivial, fun x hx hr => by rw [e 14 (by decide)]; exact M.tree' (hP.made 14 (by decide)) x hx hr, fun k x k1 k7 hx => ?_⟩
  · by_cases hk : k < 23
    · exact semOf_short (hP.made k hk) (by rw [← e k hk]; exact h)
    · rw [show (outside F P).program k x = none from hP.none k (by omega) x] at h; cases h
  · have n1 := UInt8.le_iff_toNat_le.1 k1; have n7 := UInt8.le_iff_toNat_le.1 k7; simp only [UInt8.reduceToNat] at n1 n7
    have h9 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by simp only [← UInt8.toNat_inj, UInt8.reduceToNat]; omega
    have hp : Step.place k < 23 := by rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [e _ hp]; cases h : semOf (src (Step.place k)) (comp (Step.place k)) x with
    | none =>
      rintro ⟨h1, h2⟩; rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h1 : (Tool.cat.m x).length - 1 ≤ 900000 := h1; exact M.cat' (hP.made 1 (by decide)) x hx (by omega) h
      · have h1 : (Tool.echo.m x).length - 0 ≤ 900000 := h1; exact M.echo' (hP.made 2 (by decide)) x hx (by omega) h
      · have h1 : (Tool.grep.m x).length - 1 ≤ 900000 := h1; exact M.grep' (hP.made 3 (by decide)) x hx (by omega) h
      · have h1 : (Tool.head.m x).length - 1 ≤ 900000 := h1; exact M.head' (hP.made 4 (by decide)) x hx (by omega) h
      · have h1 : (Tool.sort.m x).length - 1 ≤ 900000 := h1; exact M.sort' (hP.made 5 (by decide)) x hx (by omega) (by simpa using h2) h
      · have h1 : (Tool.wc.m x).length - 1 ≤ 900000 := h1; exact M.wc' (hP.made 6 (by decide)) x hx (by omega) h
      · have h1 : (Tool.tail.m x).length - 1 ≤ 900000 := h1; exact M.tail' (hP.made 7 (by decide)) x hx (by omega) h
      · have h1 : (Tool.hex.m x).length - 1 ≤ 900000 := h1; exact M.hex' (hP.made 17 (by decide)) x hx (by omega) h
      · have h1 : (Tool.sha256sum.m x).length - 1 ≤ 900000 := h1; exact M.sha256sum' (hP.made 18 (by decide)) x hx (by omega) h
      · have h1 : (Tool.strings.m x).length - 1 ≤ 900000 := h1; exact M.strings' (hP.made 19 (by decide)) x hx (by omega) h
      · have h1 : (Tool.cmp.m x).length - 1 ≤ 900000 := h1; exact M.cmp' (hP.made 20 (by decide)) x hx (by omega) h
      · have h1 : (Tool.du.m x).length - 1 ≤ 900000 := h1; exact M.du' (hP.made 21 (by decide)) x hx (by omega) h
      · have h1 : (Tool.help.m x).length - 1 ≤ 900000 := h1; exact M.help' (hP.made 22 (by decide)) x hx (by omega) h
    | some l =>
      rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact M.cat x l h
      · exact M.echo x l h
      · exact M.grep x l h
      · exact M.head x l h
      · exact M.sort x l h
      · exact M.wc x l h
      · exact M.tail x l h
      · exact M.hex x l h
      · exact M.sha256sum x l h
      · exact M.strings x l h
      · exact M.cmp x l h
      · exact M.du x l h
      · exact M.help x l h
/-- **how the machine is when the base begins**: assumed of start/entry.S, but for what lies in the image (code/Image.lean). `F` is the firmware, `font` with its two sizes in front -/
structure Begin (F : Firm) (P : Progs) (src : Nat → List UInt8) (comp : Nat → Alloc.CompiledA) (font : List UInt8) (s : X86KState) : Prop where
  room : Room s
  programs : Programs P src comp s.code
  gate : s.code F.gate = none
  first : UInt64.ofBitVec s.core.pc.toBitVec = UInt64.ofNat START
  loaded : Loaded F P font (fun _ => True) (memOf s)
/-- **the screen can be trusted, for the bytes on Kraken's x86-64.** From the start, whatever the firmware answers within its contract, after any number `n` of steps below 2 ^ 55:
* each picture that was on the screen when the machine waited for a key is the right one, for the disks and for the keys before it (`Good'`);
* the machine has done nothing that it must not (`Alive`): no access to memory that is not its own, no fault, no bytes that are no instruction -/
theorem right_screen {src comp sector w h font s a n r} (A : F.Apart) (D : Disks F sector) (B : Begin F P src comp (w :: h :: font) s) (M : Meant src comp) (hf : font.length = 95 * w.toNat * h.toNat) (hs : (w :: h :: font).length ≤ 65536)
    (hn : n < 2 ^ 55) (S : Steps F n ⟨s, a, []⟩ r) : Good' F P (display F w h font) (devices F sector) r.seen ∧ Alive F r := by
  have O : Ours (outside F P) := ours B.programs M
  have I : Is s prog (cpuOf s) := ⟨B.room, ⟨[], START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 B.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  have L := begins (Good := Good' F P (display F w h font) (devices F sector)) (s := a) (c := cpuOf s) A hf hs D B.loaded
  rcases (carry B.programs L s I rfl).steps B.gate rfl trivial S with q | ⟨m, r1, hm, ⟨w', ⟨q1, _⟩, al⟩, S', _, g⟩
  · exact q
  · rcases q1 with ⟨w0, b, l⟩ | d
    · exact from_loop A O b rfl rfl B.programs B.gate m 0 r1 r (by omega) ⟨w', .inl l, al⟩ g S'
    · have i := al.is; rw [d] at i; exact from_rest B.gate m r1 r _ i al.code g S'
/-- **the waits for a key come**: with a firmware that is `Able` and a screen that `Suits`, from the start to the `n`-th wait, whatever the firmware answers within its contract -/
theorem keys_come {src comp sector w h font s a n} (A : F.Apart) (D : Disks F sector) (B : Begin F P src comp (w :: h :: font) s) (M : Meant src comp) (hf : font.length = 95 * w.toNat * h.toNat) (hs : (w :: h :: font).length ≤ 65536)
    (able : F.Able) (U : Suits (display F w h font)) (hn : n ≤ 2 ^ 44) : Goes F (fun _ => True) (fun r => r.seen.length = n) ⟨s, a, []⟩ := by
  have O : Ours (outside F P) := ours B.programs M
  have I : Is s prog (cpuOf s) := ⟨B.room, ⟨[], START, rfl, Int64.toBitVec_inj.1 (UInt64.toBitVec_inj.2 B.first)⟩, fun _ _ => rfl, rfl, fun a b h => by cases h⟩
  have L : Leads F P (fun _ => True) (fun w' => w'.seen.length = n) ⟨prog, cpuOf s, a, []⟩ := begins' A hf hs D B.loaded (fun x => absurd able x) fun w0 c b T Sh => waits_come A O b U hn n (by simp) ⟨rfl, ⟨_, T⟩, Sh⟩ ⟨rfl, rfl⟩
  exact (carry B.programs L s I rfl).but fun r ⟨w', q, al⟩ => by rw [al.seen]; exact q
end Bytes
