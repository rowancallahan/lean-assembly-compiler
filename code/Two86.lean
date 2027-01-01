-- SPDX-License-Identifier: GPL-2.0-only
import Sand86
/-! # Two machines on Kraken: what a program can learn from the base
`kraken_blind` is `machine_blind` (proofs/Kin.lean) at every single step of Kraken, not only between two records. **What is assumed** stands in `Twins`, as `Pair` says it for the short processor. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
variable [P : Progs] [B : Boots]
/-- a program that runs with the rights `K` may read these blocks, on disk `i` -/
@[reducible] def reads (K : Sandbox.Rights) (i : Nat) : Scope := ⟨fun e q => (e = i % 4294967296) ∧ (Sandbox.may K.read q), fun _ _ => True, fun _ _ _ => True⟩
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {E : Sys.Mem → Prop} {L K : Sandbox.Rights} {D : Nat → Nat → List UInt8} {i : Nat} {s : Sys.State}
/-- **`G` holds of the round, and `on`: up to the prompt of the next one, too; `asked`: in such a round only blocks of our disk are read that `K` allows.** Then at each step the firmware is asked only for such blocks -/
theorem loop_asks (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) (b : Sys.Start s) {G : Sys.State → Prop}
    (asked : ∀ (d : Disks) (c : Cpu) (t : Sys.State) (o w : List UInt8) (a : Nat), G t → Head s d c t o w a → (Base.nat4 w 12 = 4 ∨ Base.nat4 w 12 = 15) → (Base.nat4 w 0 = i % 4294967296) ∧ (Sandbox.may K.read (Base.nat4 w 4 + 4294967296 * Base.nat4 w 8))) (on : ∀ (t t' : Sys.State), Sys.Rounds s t → G t → Sys.Round t t' → (Sys.Waits t') ∨ (G t'))
    (n : Nat) (p : Nat → Real) (c : Cpu) (t : Sys.State) (o w : List UInt8) (a : Nat) (g : G t) (H : Head s (p 0).disks c t o w a) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (hp : Path n p) : Until n p (Alive (S := reads K i) False) (fun r => (Stopped r) ∨ (Ended s r)) := by
  refine laps (W := False) aw (J := fun r c => ∃ (t : Sys.State) (o w : List UInt8) (a : Nat), (G t) ∧ (Head s r.disks c t o w a)) (fun r c ⟨t, o, w, a, f, H⟩ I hc => ?_) n p c ⟨t, o, w, a, g, H⟩ I hc hp
  have F1 := step (S := reads K i) b box H (asked _ _ _ _ _ _ f H) (fun _ => trivial) fun _ _ _ _ => trivial
  have g : Goes (S := reads K i) False (fun r1 => ∃ (l' : List Ins) (c' : Cpu), (Steps s t w.length r.disks r1.disks l' c') ∧ (Is r1.cpu l' c')) r := by
    refine carry_flows (S := reads K i) hP F1 r.cpu I hc ?_; intro s' d' l' c' u I' _; exact Goes.here (S := _) ⟨l', c', u, I'⟩
  refine ⟨reads K i, _, g, fun r' a _ => a, ?_⟩
  rintro r' ⟨l', c', x | ⟨rfl, x⟩, I'⟩ _
  · exact .inl (.inl ⟨l', c', x.1, I'⟩)
  · have ne : r' ≠ r := fun e => by subst e; exact moves b H x (I'.mem.symm.trans I.mem)
    obtain ⟨t', o', w', a', H', y⟩ := x
    rcases y with ⟨rfl, _⟩ | ⟨_, x, rfl, rfl, rfl⟩
    · exact .inr ⟨ne, c', ⟨_, _, _, _, f, H'⟩, I'⟩
    · rcases on _ _ H.rounds f x with g | g
      · exact .inl (.inr ⟨c', I', _, H', g⟩)
      · exact .inr ⟨ne, c', ⟨_, _, _, _, g, H'⟩, I'⟩
/-- at each step while a program runs, the firmware is asked only for blocks that `K` allows to read -/
theorem loop_reads (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) (b : Sys.Start s) (hE : ∀ (m : Sys.Mem), E m → ∀ (j : Nat), j < 4 → Sys.Right m j) (n : Nat) (p : Nat → Real) (c : Cpu) (t : Sys.State) (o w : List UInt8) (a : Nat) (R : Sys.Runs E L K D i t) (f : Sys.running (Sys.phase t))
    (H : Head s (p 0).disks c t o w a) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (hp : Path n p) : Until n p (Alive (S := reads K i) False) (fun r => (Stopped r) ∨ (Ended s r)) := by
  refine loop_asks hP aw box b (G := fun t => (Sys.Runs E L K D i t) ∧ (Sys.running (Sys.phase t))) (fun d c t o w a ⟨R, f⟩ H k => reads_typed R f H (by
    rcases Nat.lt_or_ge w.length 16 with lt | ge
    · have := H.even'; have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; rcases k with k | k <;> exact absurd k (by decide)
    · exact ge) k) (fun t t' r ⟨R, f⟩ x => ?_) n p c t o w a ⟨R, f⟩ H I hc hp
  have R' := Sys.runs_on hE R f _ x; exact R'.2.imp (fun g => Sys.round_waits b r (.inl (by unfold Sys.running at f; omega)) x g.1) fun g => ⟨R', g.1⟩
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
        | stall h1 h2 => exact .stall h1 h2
        | say h1 h2 => exact .say h1 h2
        | colour h1 h2 => exact .colour h1 h2
        | flush n l h1 h2 h3 => exact .flush n l h1 h2 h3
        | forward n h1 h2 => exact .forward n h1 h2
      · exact x.elim
    · exact absurd (p.symm.trans p') aw.one
    · exact absurd (p.symm.trans p') aw.two
  exact ⟨h1, fun b m => h2 _ _ (g b m)⟩
/-- two machines that are in the same state stay so, as long as the first one is asked only for blocks that `K` allows to read; and after a stop always -/
theorem blind_go (hP : Programs P src comp C) (aw : Away C) {N : Nat → Real → Real → Prop} (T : Twins N) {s : Sys.State} {p q : Nat → Real} (hc : (p 0).cpu.code = C) (n : Nat) (hp : ∀ (k : Nat), k < n → N k (p k) (p (k + 1))) (hq : ∀ (k : Nat), k < n → N k (q k) (q (k + 1)))
    (al : Alike K i (p 0) (q 0)) (u : Until n p (Alive (S := reads K i) False) (fun r => (Stopped r) ∨ (Ended s r))) : ∃ (m : Nat), (m = n ∨ ((m ≤ n) ∧ (Ended s (p m)))) ∧ (∀ (k : Nat), k ≤ m → Alike K i (p k) (q k)) := by
  have hp' : Path n p := fun k hk => T.next _ _ _ (hp k hk)
  have go : ∀ (m : Nat), m ≤ n → (∀ (j : Nat), j < m → Alive (S := reads K i) False (p j)) → ∀ (k : Nat), k ≤ m → Alike K i (p k) (q k) := fun m hm g k => by
    induction k with
    | zero => exact fun _ => al
    | succ k ih => exact fun hk => (g k (by omega)).alike T aw (codes hc hp' k (by omega)) (ih (by omega)) (hp k (by omega)) (hq k (by omega))
  rcases u with g | ⟨m, h1, h2 | h2, h3⟩
  · exact ⟨n, .inl rfl, go n (Nat.le_refl _) fun j hj => g j (by omega)⟩
  · refine ⟨n, .inl rfl, go n (Nat.le_refl _) fun j hj => ?_⟩; rcases Nat.lt_or_ge j m with lt | ge
    · exact h3 j lt
    · have w := (stopped_still hP aw (n - m) (fun j => p (m + j)) h2 (codes hc hp' m h1) (fun j hj => hp' (m + j) (by omega)) (j - m) (by omega)).1
      simp only [show m + (j - m) = j by omega] at w; exact w.wider (fun _ _ => False.elim) (fun _ _ => False.elim) id
  · exact ⟨m, .inr ⟨h1, h2⟩, go m h1 h3⟩
/-- **Nothing that a program learns from the base depends on a block that it may not read**, on Kraken, at every step. `t`: the round in which the typed rights were given; `u`: a round of the same command, in which a program runs; the first machine is at the head of the loop, anywhere in it. The second one, `q`, is in the same state, all registers and all of the memory, and its disks are the same in the blocks of our disk that the typed rights allow to read; all others may differ. After each of the next `n` steps they are in the same state, and these blocks are the same; or this held up to a step in which the prompt was back -/
theorem kraken_blind (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {N : Nat → Real → Real → Prop} (T : Twins N) {s t u : Sys.State} {c : Cpu} {o w : List UInt8} {a : Nat} (b : Sys.Start s) (rt : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) (run : Sys.running (Sys.phase u))
    {p q : Nat → Real} (H : Head s (p 0).disks c u o w a) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (n : Nat) (hp : ∀ (k : Nat), k < n → N k (p k) (p (k + 1))) (hq : ∀ (k : Nat), k < n → N k (q k) (q (k + 1)))
    (al : Alike (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) (p 0) (q 0)) :
    ∃ (m : Nat), (m = n ∨ ((m ≤ n) ∧ (Ended s (p m)))) ∧ (∀ (k : Nat), k ≤ m → Alike (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) (p k) (q k)) := by
  have f' : Sys.n8 t.mem (Sys.CEL + 32) = 17 := f
  obtain ⟨i, L, G⟩ := Sys.started b rt (by rw [f']; unfold Sys.starting; decide)
  have hE : ∀ (m : Sys.Mem), Sys.EL s.mem s.disk (Sys.n8 s.mem 0x1300010) (Sys.n8 s.mem 0x1300018) (Sys.Real s) i m → ∀ (j : Nat), j < 4 → Sys.Right m j := fun m h => Sys.right_of (D := s.disk) (d := i) b.2.2.2 rfl b.2.2.1 m h.1
  rw [G.inv.ours] at al ⊢
  rcases (Sys.stands hE G f' h).1 with rfl | ⟨_, l⟩ | R
  · exact absurd run (by rw [f]; unfold Sys.running; decide)
  · exfalso; unfold Sys.running Sys.phase at run; rcases l with l | ⟨l, _⟩
    · omega
    · unfold Sys.finding at l; omega
  · exact blind_go hP aw T hc n hp hq al (loop_reads hP aw box b hE n p c u o w a R run H I hc fun k hk => T.next _ _ _ (hp k hk))
/-- and this promise can be broken: a step after which the two are not alike, and no end before it -/
theorem blind_fails {s : Sys.State} {p q : Nat → Real} {n k : Nat} (h : k ≤ n) (a : ¬ Alike K i (p k) (q k)) (e : ∀ (j : Nat), j ≤ k → ¬ Ended s (p j)) : ¬ ∃ (m : Nat), (m = n ∨ ((m ≤ n) ∧ (Ended s (p m)))) ∧ (∀ (k : Nat), k ≤ m → Alike K i (p k) (q k)) := by
  rintro ⟨m, h1, h2⟩; rcases Nat.lt_or_ge m k with lt | ge
  · rcases h1 with h1 | h1
    · omega
    · exact e m (by omega) h1.2
  · exact a (h2 k ge)
end
end Sand.Bytes
