-- SPDX-License-Identifier: GPL-2.0-only
import Two86
import Loading
/-! # From the Enter key to the prompt, on Kraken
`kraken_typed` begins in the round in which the typed rights are given, `kraken_blind` where the program runs. Here both begin at the Enter key: so the time is covered, too, in which the line is read, the disk is looked at again, and the file of the program is looked for and loaded (`Command`, proofs/Loading.lean). -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
variable [P : Progs] [B : Boots]
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {b s u : Sys.State} {k : Sandbox.Rights} {name : List UInt8} {ws : List (List UInt8)} {c : Cpu} {o w : List UInt8} {a : Nat}
/-- **What is written from Enter on.** The machine started in `b`; in state `s` Enter is pressed, and the line means that a program runs with the rights `k` (`Entered`). `p 0` is at the head of the loop, anywhere in this command. In each of the next `n` states only blocks have changed since Enter that `k` allows to write, on a disk with our mark; or this held up to a state in which the prompt was back, and there -/
theorem kraken_typed_line (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) (T : Sys.Entered b s k name ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) {n : Nat} {p : Nat → Real}
    (H : Head b (p 0).disks c u o w a) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (hp : Path n p) :
    Until n p (fun r => Within b.disk k s.disk r.disks) (fun r => (Ended b r) ∧ (Within b.disk k s.disk r.disks)) := by
  have U : Until n p (fun r => Within b.disk k s.disk r.disks) (fun r => ((Stopped r) ∨ (Ended b r)) ∧ (Within b.disk k s.disk r.disks)) := by
    refine laps (W := True) aw (J := fun r c => ∃ (t : Sys.State) (o w : List UInt8) (a : Nat), (Sys.Command s t) ∧ (t = s ∨ Sys.phase t ≠ 3) ∧ (Head b r.disks c t o w a)) (fun r c ⟨t, o, w, a, h, f, H⟩ I hc => ?_) n p c ⟨u, o, w, a, h, f, H⟩ I hc hp
    have g : Goes (S := orders t) True (fun r1 => ∃ (l' : List Ins) (c' : Cpu), (Steps b t w.length r.disks r1.disks l' c') ∧ (Is r1.cpu l' c')) r := by
      refine carry_flows (S := orders t) hP (step_orders T.start box H) r.cpu I hc ?_; intro s' d' l' c' u I' _; exact Goes.here (S := _) ⟨l', c', u, I'⟩
    refine ⟨orders t, _, g, fun r' _ t' => command_amid T h f H t', ?_⟩
    rintro r' ⟨l', c', x | ⟨rfl, x⟩, I'⟩ t'
    · exact .inl ⟨.inl ⟨l', c', x.1, I'⟩, command_amid T h f H t'⟩
    · have ne : r' ≠ r := fun e => by subst e; exact moves T.start H x (I'.mem.symm.trans I.mem)
      obtain ⟨t2, o', w', a', H', y⟩ := x
      rcases y with ⟨rfl, _⟩ | ⟨_, R, rfl, rfl, rfl⟩
      · exact .inr ⟨ne, c', ⟨_, _, _, _, h, f, H'⟩, I'⟩
      · rcases Classical.em (Sys.phase t2 = 3) with q | q
        · exact .inl ⟨.inr ⟨c', I', t2, H', q⟩, command_amid T h f H t'⟩
        · exact .inr ⟨ne, c', ⟨_, _, _, _, Sys.command_next h f R, .inr q, H'⟩, I'⟩
  rcases U with w | ⟨m, h1, ⟨st | st, kept⟩, before⟩
  · exact .inl w
  · refine .inl fun k hk => ?_; rcases Nat.lt_or_ge k m with lt | ge
    · exact before k lt
    · have w := (stopped_still hP aw (n - m) (fun j => p (m + j)) st (codes hc hp m h1) (fun j hj => hp (m + j) (by omega)) (k - m) (by omega)).2
      simp only [show m + (k - m) = k by omega, Nat.add_zero] at w; rw [w]; exact kept
  · exact .inr ⟨m, h1, ⟨st, kept⟩, before⟩
/-- **What can be learned from Enter on.** The first machine as in `kraken_typed_line`. The second one, `q`, is in the same state, all registers and all of the memory, and its disks are the same in the blocks of our disk that `Sys.shared s k` allows to read: those that `k` allows, blocks 0 and 1, and partition 1, where the files of the programs lie; all others may differ. After each of the next `n` steps they are in the same state, and these blocks are the same; or this held up to a step in which the prompt was back -/
theorem kraken_blind_line (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {N : Nat → Real → Real → Prop} (Tw : Twins N) (T : Sys.Entered b s k name ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3)
    {p q : Nat → Real} (H : Head b (p 0).disks c u o w a) (I : Is (p 0).cpu (behind Code.loop) c) (hc : (p 0).cpu.code = C) (n : Nat) (hp : ∀ (j : Nat), j < n → N j (p j) (p (j + 1))) (hq : ∀ (j : Nat), j < n → N j (q j) (q (j + 1)))
    (al : Alike (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) (p 0) (q 0)) :
    ∃ (m : Nat), (m = n ∨ ((m ≤ n) ∧ (Ended b (p m)))) ∧ (∀ (j : Nat), j ≤ m → Alike (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) (p j) (q j)) := by
  refine blind_go hP aw Tw hc n hp hq al (loop_asks hP aw box T.start (G := fun t => (Sys.Command s t) ∧ (t = s ∨ Sys.phase t ≠ 3)) (fun d c t o w a ⟨h, f⟩ H k4 => command_asked T h f H k4) (fun t t' ⟨h, f⟩ x => ?_) n p c u o w a ⟨h, f⟩ H I hc fun j hj => Tw.next _ _ _ (hp j hj))
  rcases Classical.em (Sys.phase t' = 3) with q | q
  · exact .inl q
  · exact .inr ⟨Sys.command_next h f x, .inr q⟩
end
end Sand.Bytes
