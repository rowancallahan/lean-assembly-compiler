-- SPDX-License-Identifier: GPL-2.0-only
import Sand86
/-! # Two machines on Kraken: what a program can learn from the base
`kraken_blind` is `machine_blind` (proofs/Kin.lean) at every single step of Kraken, not only between two records. **What is assumed** stands in `Twins`, as `Pair` says it for the short processor. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
variable [P : Progs] [B : Boots]
section
variable [S : Scope] {W : Prop} {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {Q : Real → Prop}
theorem next_code {r r' : Real} (h : Next r r') : r'.cpu.code = r.cpu.code := by
  cases h with
  | instr e => exact runs_code (runs_one e)
  | gate _ G => exact G.comes.code
  | enter _ E => exact E.comes.code
  | begun _ E => exact E.comes.code
theorem Goes.next (aw : Away C) {r : Real} (g : Goes W Q r) (hc : r.cpu.code = C) : (Q r) ∨ ((Alive W r) ∧ (∀ (r' : Real), Next r r' → Goes W Q r')) := by
  have stuck : ∀ {s s' : X86KState} {a : UInt64}, s.code = C → C a = none → pcOf s = a → x86K.step s = some s' → False := fun hc ha hp e => by
    have := no_step (by rw [hp, hc]; exact ha); rw [this] at e; cases e
  cases g with
  | here q => exact .inl q
  | instr e g =>
    refine .inr ⟨.inl ⟨_, e⟩, fun r' N => ?_⟩; cases N with
    | instr e' => cases e.symm.trans e'; exact g
    | gate p _ => exact (stuck hc aw.gate p e).elim
    | enter p _ => exact (stuck hc aw.boss p e).elim
    | begun p _ => exact (stuck hc aw.sixteen p e).elim
  | gate p a g =>
    refine .inr ⟨.inr (.inl ⟨p, a⟩), fun r' N => ?_⟩; cases N with
    | instr e => exact (stuck hc aw.gate p e).elim
    | gate _ G => exact g _ G
    | enter p' _ => exact absurd (p.symm.trans p') aw.one
    | begun p' _ => exact absurd (p.symm.trans p') aw.two
  | enter p a g =>
    refine .inr ⟨.inr (.inr (.inl ⟨p, a⟩)), fun r' N => ?_⟩; cases N with
    | instr e => exact (stuck hc aw.boss p e).elim
    | gate p' _ => exact absurd (p'.symm.trans p) aw.one
    | enter _ E => exact g _ E
    | begun p' _ => exact absurd (p.symm.trans p') aw.three
  | begun p g =>
    refine .inr ⟨.inr (.inr (.inr p)), fun r' N => ?_⟩; cases N with
    | instr e => exact (stuck hc aw.sixteen p e).elim
    | gate p' _ => exact absurd (p'.symm.trans p) aw.two
    | enter p' _ => exact absurd (p'.symm.trans p) aw.three
    | begun _ E => exact g _ E
/-- `Goes`, along one path `p` of `n` steps -/
theorem Goes.path (aw : Away C) (n : Nat) : ∀ (p : Nat → Real), Goes W Q (p 0) → (p 0).cpu.code = C → (∀ (k : Nat), k < n → Next (p k) (p (k + 1))) →
    (∀ (k : Nat), k ≤ n → Alive W (p k)) ∨ (∃ (k : Nat), (k ≤ n) ∧ (Q (p k)) ∧ ((p k).cpu.code = C) ∧ (∀ (j : Nat), j < k → Alive W (p j))) := by
  induction n with
  | zero =>
    intro p g hc _; rcases g.next aw hc with q | ⟨a, _⟩
    · exact .inr ⟨0, Nat.le_refl _, q, hc, fun j h => by omega⟩
    · exact .inl fun k h => by rw [show k = 0 by omega]; exact a
  | succ n ih =>
    intro p g hc h; rcases g.next aw hc with q | ⟨a, g'⟩
    · exact .inr ⟨0, Nat.zero_le _, q, hc, fun j h => by omega⟩
    · have N := h 0 (by omega)
      rcases ih (fun k => p (k + 1)) (g' _ N) ((next_code N).trans hc) fun k hk => h (k + 1) (by omega) with q | ⟨k, h1, h2, h3, h4⟩
      · refine .inl fun k hk => ?_; cases k with
        | zero => exact a
        | succ k => exact q k (by omega)
      · refine .inr ⟨k + 1, by omega, h2, h3, fun j hj => ?_⟩; cases j with
        | zero => exact a
        | succ j => exact h4 j (by omega)
end
/-- a program that runs with the rights `K` may read these blocks, on disk `i` -/
@[reducible] def reads (K : Sandbox.Rights) (i : Nat) : Scope := ⟨fun e q => (e = i % 4294967296) ∧ (Sandbox.may K.read q), fun _ _ => True⟩
/-- the command is over: the base has stopped, or it is at the head of its loop and the prompt is back -/
def Ended (s : Sys.State) (r : Real) : Prop := (Stopped r) ∨ (∃ (c : Cpu), (Is r.cpu (behind Code.loop) c) ∧ (Prompt s r.disks c))
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {E : Sys.Mem → Prop} {L K : Sandbox.Rights} {D : Nat → Nat → List UInt8} {i : Nat} {s : Sys.State}
/-- at each step while a program runs, the firmware is asked only for blocks that `K` allows to read -/
theorem loop_reads (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) (b : Sys.Start s) (hE : ∀ (m : Sys.Mem), E m → ∀ (j : Nat), j < 4 → Sys.Right m j) (n : Nat) :
    ∀ (p : Nat → Real) (c : Cpu) (t : Sys.State) (o w : List UInt8) (a : Nat), Sys.Runs E L K D i t → Sys.running (Sys.phase t) → Head s (p 0).disks c t o w a → Is (p 0).cpu (behind Code.loop) c → (p 0).cpu.code = C → (∀ (k : Nat), k < n → Next (p k) (p (k + 1))) →
    (∀ (k : Nat), k ≤ n → Alive (S := reads K i) False (p k)) ∨ (∃ (k : Nat), (k ≤ n) ∧ (Ended s (p k)) ∧ (∀ (j : Nat), j < k → Alive (S := reads K i) False (p j))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p c t o w a R f H I hc h
    letI S : Scope := reads K i
    have F1 := step (S := S) b box H (fun k => reads_typed R f H (by
      rcases Nat.lt_or_ge w.length 16 with lt | ge
      · have := H.even'; have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; rcases k with k | k <;> exact absurd k (by decide)
      · exact ge) k) fun _ => trivial
    have g : Goes (S := S) False (fun r1 => ∃ (l' : List Ins) (c' : Cpu), (Steps s t w.length (p 0).disks r1.disks l' c') ∧ (Is r1.cpu l' c')) (p 0) :=
      carry_flows (S := S) hP F1 (p 0).cpu I hc fun s' d' l' c' u I' _ => .here ⟨l', c', u, I'⟩
    rcases g.path aw n p hc h with q | ⟨k, h1, ⟨l', c', x, I'⟩, h3, h4⟩
    · exact .inl q
    · rcases x with ⟨x, _⟩ | ⟨rfl, x⟩
      · exact .inr ⟨k, h1, .inl ⟨l', c', x, I'⟩, h4⟩
      · rcases Nat.eq_zero_or_pos k with k0 | k0
        · subst k0; exact (moves b H x (I'.mem.symm.trans I.mem)).elim
        · have on : ∀ (t' : Sys.State) (o' w' : List UInt8) (a' : Nat), Head s (p k).disks c' t' o' w' a' → Sys.Runs E L K D i t' → Sys.running (Sys.phase t') → _ := fun t' o' w' a' H' R' f' =>
            ih (n - k) (by omega) (fun j => p (k + j)) c' t' o' w' a' R' f' H' I' h3 fun j hj => h (k + j) (by omega)
          have join : _ → (∀ (k : Nat), k ≤ n → Alive (S := reads K i) False (p k)) ∨ (∃ (k : Nat), (k ≤ n) ∧ (Ended s (p k)) ∧ (∀ (j : Nat), j < k → Alive (S := reads K i) False (p j))) := fun (z : (∀ (j : Nat), j ≤ n - k → Alive (S := reads K i) False (p (k + j))) ∨ (∃ (j : Nat), (j ≤ n - k) ∧ (Ended s (p (k + j))) ∧ (∀ (j' : Nat), j' < j → Alive (S := reads K i) False (p (k + j'))))) => by
            rcases z with z | ⟨j, z1, z2, z3⟩
            · refine .inl fun j hj => ?_; rcases Nat.lt_or_ge j k with lt | ge
              · exact h4 j lt
              · have := z (j - k) (by omega); rwa [show k + (j - k) = j by omega] at this
            · refine .inr ⟨k + j, by omega, z2, fun j' hj => ?_⟩; rcases Nat.lt_or_ge j' k with lt | ge
              · exact h4 j' lt
              · have := z3 (j' - k) (by omega); rwa [show k + (j' - k) = j' by omega] at this
          obtain ⟨t', o', w', a', H', y⟩ := x
          rcases y with ⟨rfl, _⟩ | ⟨_, x, rfl, rfl, rfl⟩
          · exact join (on _ _ _ _ H' R f)
          · have R' := Sys.runs_on hE R f _ x
            rcases R'.2 with g | g
            · exact .inr ⟨k, h1, .inr ⟨c', I', _, H', g.1⟩, h4⟩
            · exact join (on _ _ _ _ H' R' g.1)
end
/-- **what is assumed of two machines side by side**: `N k` is what step `k` may do, in both, with what comes from outside in it, for example which key is pressed. It keeps to `Next`. If both are in the same state, and it is not the case that the firmware is asked for a block that is different on their disks, then they are in the same state after it, too, and each block that was the same on both disks still is -/
structure Twins (N : Nat → Real → Real → Prop) : Prop where
  next : ∀ (k : Nat) (r r' : Real), N k r r' → Next r r'
  same : ∀ (k : Nat) (r q r' q' : Real), r.cpu = q.cpu → N k r r' → N k q q' → (pcOf r.cpu = B.gate → Asks (fun i b => r.disks i b = q.disks i b) (fun _ _ => True) (cpuOf r.cpu)) → (r'.cpu = q'.cpu) ∧ (∀ (i b : Nat), r.disks i b = q.disks i b → r'.disks i b = q'.disks i b)
/-- both machines are in the same state, and the blocks that `K` allows to read are the same -/
def Alike (K : Sandbox.Rights) (i : Nat) (r q : Real) : Prop := (r.cpu = q.cpu) ∧ (Agree K i r.disks q.disks)
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {K : Sandbox.Rights} {i : Nat}
theorem Alive.alike {N : Nat → Real → Real → Prop} (T : Twins N) (aw : Away C) {k : Nat} {r q r' q' : Real} (hc : r.cpu.code = C) (a : Alive (S := reads K i) False r) (h : Alike K i r q) (n1 : N k r r') (n2 : N k q q') : Alike K i r' q' := by
  obtain ⟨e, g⟩ := h
  obtain ⟨h1, h2⟩ := T.same k r q r' q' e n1 n2 fun p => by
    rcases a with ⟨s', x⟩ | ⟨_, x⟩ | ⟨p', _⟩ | p'
    · have := no_step (by rw [p, hc]; exact aw.gate); rw [this] at x; cases x
    · rcases x with x | ⟨x, _⟩
      · cases x with
        | read i' b h1 h2 h3 => exact .read i' b h1 h2 (by rw [h3.1]; exact g _ h3.2)
        | write i' b h1 h2 _ => exact .write i' b h1 h2 trivial
        | handle x h1 h2 h3 => exact .handle x h1 h2 h3
        | copy x n h1 h2 h3 h4 => exact .copy x n h1 h2 h3 h4
        | give a b n h1 h2 h3 h4 h5 h6 h7 => exact .give a b n h1 h2 h3 h4 h5 h6 h7
        | wait h1 h2 h3 h4 => exact .wait h1 h2 h3 h4
        | stroke h1 h2 h3 => exact .stroke h1 h2 h3
        | say h1 h2 => exact .say h1 h2
        | colour h1 h2 => exact .colour h1 h2
        | flush n l h1 h2 h3 => exact .flush n l h1 h2 h3
        | forward n h1 h2 => exact .forward n h1 h2
      · exact x.elim
    · exact absurd (p.symm.trans p') aw.one
    · exact absurd (p.symm.trans p') aw.two
  exact ⟨h1, fun b m => h2 _ _ (g b m)⟩
/-- **Nothing that a program learns from the base depends on a block that it may not read**, on Kraken, at every step. `t`: the round in which the typed rights were given; `u`: a round of the same command, in which a program runs; the first machine is at the head of the loop, anywhere in it. The second one, `q`, is in the same state, all registers and all of the memory, and its disks are the same in the blocks of our disk that the typed rights allow to read; all others may differ. After each of the next `n` steps they are in the same state, and these blocks are the same; or this held up to a step in which the command was over -/
theorem kraken_blind (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {N : Nat → Real → Real → Prop} (T : Twins N) {s t u : Sys.State} {c : Cpu} {o w : List UInt8} {a : Nat} (b : Sys.Start s) (rt : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) (run : Sys.running (Sys.phase u))
    {p q : Nat → Real} (H : Head s (p 0).disks c u o w a) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (n : Nat) (hp : ∀ (k : Nat), k < n → N k (p k) (p (k + 1))) (hq : ∀ (k : Nat), k < n → N k (q k) (q (k + 1)))
    (al : Alike (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) (p 0) (q 0)) :
    ∃ (m : Nat), (m = n ∨ ((m ≤ n) ∧ (Ended s (p m)))) ∧ (∀ (k : Nat), k ≤ m → Alike (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) (p k) (q k)) := by
  have f' : Sys.n8 t.mem (Sys.CEL + 32) = 17 := f
  obtain ⟨i, L, G⟩ := Sys.started b rt (by rw [f']; unfold Sys.starting; decide)
  have hE : ∀ (m : Sys.Mem), Sys.EL s.mem s.disk (Sys.n8 s.mem 0x1300010) (Sys.n8 s.mem 0x1300018) (Sys.Real s) i m → ∀ (j : Nat), j < 4 → Sys.Right m j := fun m h => Sys.right_of (D := s.disk) (d := i) b.2.2.2 rfl b.2.2.1 m h.1
  rw [G.inv.ours] at al ⊢
  have codes : ∀ (k : Nat), k ≤ n → (p k).cpu.code = C := fun k => by
    induction k with
    | zero => exact fun _ => hc
    | succ k ih => exact fun hk => (next_code (T.next _ _ _ (hp k (by omega)))).trans (ih (by omega))
  have go : ∀ (m : Nat), m ≤ n → (∀ (j : Nat), j < m → Alive (S := reads (Sys.typed t.next) i) False (p j)) → ∀ (k : Nat), k ≤ m → Alike (Sys.typed t.next) i (p k) (q k) := fun m hm g k => by
    induction k with
    | zero => exact fun _ => al
    | succ k ih => exact fun hk => (g k (by omega)).alike T aw (codes k (by omega)) (ih (by omega)) (hp k (by omega)) (hq k (by omega))
  rcases (Sys.stands hE G f' h).1 with rfl | ⟨_, l⟩ | R
  · exact absurd run (by rw [f]; unfold Sys.running; decide)
  · exfalso; unfold Sys.running Sys.phase at run; rcases l with l | ⟨l, _⟩
    · omega
    · unfold Sys.finding at l; omega
  · rcases loop_reads hP aw box b hE n p c u o w a R run H I hc fun k hk => T.next _ _ _ (hp k hk) with g | ⟨m, h1, h2, h3⟩
    · exact ⟨n, .inl rfl, go n (Nat.le_refl _) fun j hj => g j (by omega)⟩
    · exact ⟨m, .inr ⟨h1, h2⟩, go m h1 h3⟩
end
end Sand.Bytes
