-- SPDX-License-Identifier: GPL-2.0-only
import Line86
import Loaded86
import Claims
/-! # Each promise, said of any machine; ours keeps it, and bad ones do not
A theorem can be true and say nothing, and that is hard to see (up to d1e791329 it was so with some of ours). So here each promise on Kraken is a definition with the MACHINE as its parameter: `R k r r'`, what step `k` may do. Then there is, for each one, a theorem that ours keeps it (`.._ours`), and that a machine that does the forbidden thing in step `j` does not keep it, for EVERY number `j` (`.._bad`): for `j = 0`, in its first step, and for any later one.
The bad machines are as good as they can be in all other steps: for `kraken_never` it is our own machine (`Next`), which comes to the same places and does the wrong thing only once. For the others it is one that stands still but for step `j`; so that the promise holds up to there, and nothing but step `j` breaks it. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open _root_.Code (Ins)
variable [P : Progs] [B : Boots]
/-- a machine: what step `k` may do -/
def Machine := Nat → Real → Real → Prop
/-- `p 0`, .. `p n` is a run of it -/
def Machine.Runs (R : Machine) (n : Nat) (p : Nat → Real) : Prop := ∀ (k : Nat), k < n → R k (p k) (p (k + 1))
/-- our machine: Kraken with the base's code, the firmware, around.S and the processes -/
def ours : Machine := fun _ => Next
/-! ## The wrong step (`spoil`, proofs/Claims.lean: a block is another one) -/
theorem spoil_else {e q e' q' : Nat} (d : Disks) (h : ¬ (e' = e ∧ q' = q)) : spoil e q d e' q' = d e' q' := if_neg h
/-- no rights allow all blocks -/
theorem some_block (l : List Sandbox.Space) : ∃ (q : Nat), ¬ Sandbox.may l q := by
  suffices h : ∃ (m : Nat), ∀ s ∈ l, s.first + s.count ≤ m by
    obtain ⟨m, h⟩ := h; exact ⟨m, fun ⟨s, hs, a, b⟩ => by have := h s hs; omega⟩
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons s l ih => obtain ⟨m, h⟩ := ih; exact ⟨m + (s.first + s.count), fun x hx => (List.mem_cons.1 hx).elim (fun e => by subst e; omega) fun hx => by have := h x hx; omega⟩
/-- `R`, but in step `j` nothing happens except that block `q` of disk `e` is spoilt: no question to the firmware, no record -/
def Machine.writes (R : Machine) (j e q : Nat) : Machine := fun k r r' => if k = j then r' = ⟨r.cpu, spoil e q r.disks⟩ else R k r r'
/-- a machine that does nothing -/
def still : Machine := fun _ r r' => r' = r
/-- it does nothing, but in step `j` it goes to the next byte if block `q` of disk `e` holds `x`: so it has learned something of this block -/
def peeks (j e q : Nat) (x : List UInt8) : Machine := fun k r r' => r' = if k = j ∧ r.disks e q = x then ⟨{ r.cpu with core := { r.cpu.core with pc := r.cpu.core.pc + 1 } }, r.disks⟩ else r
section
variable {src : Nat → List UInt8} {comp : Nat → CompiledA} {C : UInt64 → Option UInt8} {b s t u : Sys.State} {k : Sandbox.Rights} {name : List UInt8} {ws : List (List UInt8)} {c : Cpu} {o w : List UInt8} {a : Nat}
/-! ## `kraken_never` -/
/-- from each start that is `Loaded`, with any disks `d`, in each state of each run: no block has changed that its disk does not allow, and the machine has done nothing that it must not -/
def ClaimNever (src : Nat → List UInt8) (comp : Nat → CompiledA) (R : Machine) : Prop := ∀ (s : X86KState), Loaded src comp s → ∀ (d : Disks) (n : Nat) (p : Nat → Real), p 0 = ⟨s, d⟩ → R.Runs n p → ∀ (k : Nat), k ≤ n → (Alive (S := allowed d) True (p k)) ∧ (Kept d (p k).disks)
theorem never_ours : ClaimNever src comp ours := fun _ A d n p e h k hk => kraken_never A d n p e h k hk
/-- **our own machine, but in step `j`, whichever it is, it spoils block 0 of disk `e`**: it breaks the promise. `run`: there is a run of ours that comes so far; for the start of Loaded86.lean `it_runs` gives one for every `j` -/
theorem never_bad {s : X86KState} (A : Loaded src comp s) (d : Disks) (j e : Nat) (run : ∃ (p : Nat → Real), (p 0 = ⟨s, d⟩) ∧ (Path j p)) : ¬ ClaimNever src comp (ours.writes j e 0) := fun claim => by
  obtain ⟨p, e0, hp⟩ := run
  let p' : Nat → Real := fun k => if k ≤ j then p k else ⟨(p j).cpu, spoil e 0 (p j).disks⟩
  have r : (ours.writes j e 0).Runs (j + 1) p' := fun k hk => by
    unfold Machine.writes; dsimp only [p']; by_cases h : k = j
    · subst h; rw [if_pos rfl, if_neg (by omega), if_pos (Nat.le_refl _)]
    · rw [if_neg h, if_pos (by omega), if_pos (by omega)]; exact hp k (by omega)
  have start : p' 0 = ⟨s, d⟩ := by dsimp only [p']; rw [if_pos (Nat.zero_le _)]; exact e0
  have good := (claim s A d _ p' start r j (by omega)).2 e 0; have bad := (claim s A d _ p' start r (j + 1) (Nat.le_refl _)).2 e 0
  dsimp only [p'] at good bad; rw [if_pos (Nat.le_refl _)] at good; rw [if_neg (by omega)] at bad
  exact spoil_there e 0 _ ((bad.resolve_right no_zero).trans (good.resolve_right no_zero).symm)
/-- the same for the start of Loaded86.lean, where nothing is left open but nano's compiler: our machine, with one wrong write in step `j`, for every `j` and every disk `e` -/
theorem small_never_bad (s0 : X86KState) (made : ∀ k < 6, compileNanoX86 (SrcC.mk (src k)) = some (comp k)) (sem : ∀ k < 6, ∀ x l, semOf (src k) (comp k) x = some l → l = six.sem k x) (fit : ∀ k < 6, (comp k).code.length ≤ 0x100000) (d : Disks) (j e : Nat) :
    ¬ ClaimNever (P := six) (B := small) src comp ((ours (B := small)).writes j e 0) := never_bad (P := six) (B := small) (loaded_met comp s0 made sem fit) d j e (it_runs comp s0 made sem fit d j)
/-! ## `kraken_typed` -/
/-- the round begins in which the typed rights are given; then in each state up to the next prompt only blocks have changed that they allow -/
def ClaimTyped (C : UInt64 → Option UInt8) (R : Machine) : Prop := ∀ (s0 t : Sys.State) (n : Nat) (p : Nat → Real) (c : Cpu), Sys.Start s0 → Turn s0 t (p 0).disks c → Sys.phase t = 17 → Is (p 0).cpu (behind Code.loop) c → (p 0).cpu.code = C → R.Runs n p →
  Until n p (fun r => Within s0.disk (Sys.typed t.next) (p 0).disks r.disks) (fun r => (Ended s0 r) ∧ (Within s0.disk (Sys.typed t.next) (p 0).disks r.disks))
theorem typed_ours (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) : ClaimTyped C ours := fun _ _ _ _ _ b H f I hc hp => kraken_typed hP aw box b H f I hc hp
/-- the run of the machine that stands still but for step `j` -/
def stands (r : Real) (j e q : Nat) : Nat → Real := fun k => if k ≤ j then r else ⟨r.cpu, spoil e q r.disks⟩
theorem stands_runs (r : Real) (j e q : Nat) : (still.writes j e q).Runs (j + 1) (stands r j e q) := fun k hk => by
  unfold Machine.writes stands; by_cases h : k = j
  · subst h; rw [if_pos rfl, if_neg (by omega), if_pos (Nat.le_refl _)]
  · rw [if_neg h, if_pos (by omega), if_pos (by omega)]; rfl
/-- **it spoils a block in step `j` that the typed rights do not allow**: it breaks the promise, for each start of which the promise speaks -/
theorem typed_bad {s0 t : Sys.State} {r : Real} {c : Cpu} (b : Sys.Start s0) (H : Turn s0 t r.disks c) (f : Sys.phase t = 17) (I : Is r.cpu (behind Code.loop) c) (hc : r.cpu.code = C) (j e q : Nat) (no : ¬ Sandbox.may (Sys.typed t.next).write q) : ¬ ClaimTyped C (still.writes j e q) := fun claim => by
  have z : stands r j e q 0 = r := if_pos (Nat.zero_le _)
  have g := claim s0 t (j + 1) (stands r j e q) c b (by rw [z]; exact H) f (by rw [z]; exact I) (by rw [z]; exact hc) (stands_runs r j e q); rw [z] at g
  have bad : ¬ Within s0.disk (Sys.typed t.next) r.disks (stands r j e q (j + 1)).disks := fun h => by
    have := h e q; unfold stands at this; rw [if_neg (by omega)] at this; exact this.elim (spoil_there e q _) fun h => no h.2
  refine Until.fails (Nat.le_refl (j + 1)) bad (fun i hi h => ?_) g
  by_cases l : i ≤ j
  · have : stands r j e q i = r := if_pos l
    rw [this] at h; exact not_ended H I (.inr fun h => by have := h.1; omega) h.1
  · rw [show i = j + 1 by omega] at h; exact bad h.2
/-! ## `kraken_typed_line` -/
/-- the same from the moment at which Enter is pressed, or from any later place of the command on -/
def ClaimTypedLine (C : UInt64 → Option UInt8) (R : Machine) : Prop := ∀ (b s u : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (n : Nat) (p : Nat → Real) (c : Cpu) (o w : List UInt8) (a : Nat), Sys.Entered b s k name ws → Sys.Command s u → (u = s ∨ Sys.phase u ≠ 3) →
  Head b (p 0).disks c u o w a → Is (p 0).cpu (behind Code.loop) c → (p 0).cpu.code = C → R.Runs n p → Until n p (fun r => Within b.disk k s.disk r.disks) (fun r => (Ended b r) ∧ (Within b.disk k s.disk r.disks))
theorem typed_line_ours (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) : ClaimTypedLine C ours := fun _ _ _ _ _ _ _ _ _ _ _ _ T h f H I hc hp => kraken_typed_line hP aw box T h f H I hc hp
/-- **it spoils a block in step `j` that `k` does not allow**, for example at once when Enter is pressed (`u = s`, `j = 0`), or later, while the line is read, the file is loaded, or the program runs -/
theorem typed_line_bad {r : Real} (T : Sys.Entered b s k name ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) (H : Head b r.disks c u o w a) (I : Is r.cpu (behind Code.loop) c) (hc : r.cpu.code = C) (j e q : Nat) (no : ¬ Sandbox.may k.write q) : ¬ ClaimTypedLine C (still.writes j e q) := fun claim => by
  have z : stands r j e q 0 = r := if_pos (Nat.zero_le _)
  have g := claim b s u k name ws (j + 1) (stands r j e q) c o w a T h f (by rw [z]; exact H) (by rw [z]; exact I) (by rw [z]; exact hc) (stands_runs r j e q)
  have now := (command_writes T h f H).2 e q
  refine typed_line_fails T f (by rw [z]; exact H) (by rw [z]; exact I) (Nat.le_refl (j + 1)) (fun h => ?_) (fun i _ hi h => ?_) g
  · have := h e q; unfold stands at this; rw [if_neg (by omega)] at this
    exact spoil_there e q _ ((this.resolve_right fun h => no h.2).trans (now.resolve_right fun h => no h.2).symm)
  · have : stands r j e q i = r := if_pos (by omega)
    rw [this] at h; exact line_not_ended T f H I h
/-! ## `kraken_blind` and `kraken_blind_line` -/
/-- two runs of the machine, from the same state, with disks that are the same where `K` allows to read: after each step they are in the same state, up to a prompt -/
def Same (R : Machine) (s : Sys.State) (K : Sandbox.Rights) (i : Nat) (r r' : Real) : Prop := ∀ (n : Nat) (p q : Nat → Real), p 0 = r → q 0 = r' → R.Runs n p → R.Runs n q → ∃ (m : Nat), (m = n ∨ ((m ≤ n) ∧ (Ended s (p m)))) ∧ (∀ (k : Nat), k ≤ m → Alike K i (p k) (q k))
/-- while a program runs -/
def ClaimBlind (C : UInt64 → Option UInt8) (R : Machine) : Prop := ∀ (s t u : Sys.State) (c : Cpu) (o w : List UInt8) (a : Nat) (r r' : Real), Sys.Start s → Sys.Rounds s t → Sys.phase t = 17 → Sys.Through t u → Sys.running (Sys.phase u) → Head s r.disks c u o w a → Is r.cpu (behind Code.loop) c → r.cpu.code = C →
  Alike (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) r r' → Same R s (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) r r'
/-- `N`: our machine, with what comes from outside in it, as `Twins` says -/
theorem blind_ours (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {N : Machine} (T : Twins N) : ClaimBlind C N := fun _ _ _ _ _ _ _ _ _ b rt f h run H I hc al n p q ep eq hp hq => by
  subst ep eq; exact kraken_blind hP aw box T b rt f h run H I hc n hp hq al
/-- from Enter on -/
def ClaimBlindLine (C : UInt64 → Option UInt8) (R : Machine) : Prop := ∀ (b s u : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (c : Cpu) (o w : List UInt8) (a : Nat) (r r' : Real), Sys.Entered b s k name ws → Sys.Command s u → (u = s ∨ Sys.phase u ≠ 3) → Head b r.disks c u o w a → Is r.cpu (behind Code.loop) c → r.cpu.code = C →
  Alike (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) r r' → Same R b (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) r r'
theorem blind_line_ours (hP : Programs P src comp C) (aw : Away C) (box : Boxed (Boots.firm)) {N : Machine} (Tw : Twins N) : ClaimBlindLine C N := fun _ _ _ _ _ _ _ _ _ _ _ _ T h f H I hc al n p q ep eq hp hq => by
  subst ep eq; exact kraken_blind_line hP aw box Tw T h f H I hc n hp hq al
/-- a second machine, in the same state, whose disk differs only in a block that `K` does not allow to read -/
theorem alike_spoil {K : Sandbox.Rights} {i q : Nat} (r : Real) (no : ¬ Sandbox.may K.read q) : Alike K i r ⟨r.cpu, spoil (i % 4294967296) q r.disks⟩ := ⟨rfl, fun x hx => (spoil_else _ fun h => no (by rw [← h.2]; exact hx)).symm⟩
/-- the machine that looks at this block in step `j` tells the two apart -/
theorem peeks_same {s : Sys.State} {K : Sandbox.Rights} {i : Nat} (r : Real) (j q : Nat) (no : ¬ Ended s r) : ¬ Same (peeks j (i % 4294967296) q (r.disks (i % 4294967296) q)) s K i r ⟨r.cpu, spoil (i % 4294967296) q r.disks⟩ := fun g => by
  let e := i % 4294967296; let r1 : Real := ⟨{ r.cpu with core := { r.cpu.core with pc := r.cpu.core.pc + 1 } }, r.disks⟩; let r' : Real := ⟨r.cpu, spoil e q r.disks⟩
  obtain ⟨m, h1, h2⟩ := g (j + 1) (fun k => if k ≤ j then r else r1) (fun _ => r') (if_pos (Nat.zero_le _)) rfl (fun k hk => by
      dsimp only; rw [if_pos (by omega : k ≤ j)]; by_cases h : k = j
      · subst h; rw [if_neg (by omega)]; unfold peeks; rw [if_pos ⟨rfl, rfl⟩]
      · rw [if_pos (by omega : k + 1 ≤ j)]; unfold peeks; rw [if_neg fun x => h x.1]) (fun k _ => by unfold peeks; rw [if_neg fun x => spoil_there e q r.disks x.2])
  by_cases l : m ≤ j
  · rcases h1 with h1 | ⟨_, h1⟩
    · omega
    · rw [if_pos l] at h1; exact no h1
  · have := (h2 m (Nat.le_refl _)).1; rw [if_neg l] at this
    have := congrArg (fun s : X86KState => s.core.pc) this; dsimp only [r1, r'] at this
    exact absurd this (by intro h; have := congrArg Int64.toBitVec h; simp at this)
/-- **it looks in step `j` at a block of our disk that the typed rights do not allow to read**, and does something else, depending on what is there -/
theorem blind_bad {r : Real} (b : Sys.Start s) (rt : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) (run : Sys.running (Sys.phase u)) (H : Head s r.disks c u o w a) (I : Is r.cpu (behind Code.loop) c) (hc : r.cpu.code = C) (j q : Nat) (no : ¬ Sandbox.may (Sys.typed t.next).read q) :
    ¬ ClaimBlind C (peeks j (Sys.n8 t.mem (Sys.CEL + 72) % 4294967296) q (r.disks (Sys.n8 t.mem (Sys.CEL + 72) % 4294967296) q)) := fun claim =>
  peeks_same r j q (not_ended H I (.inr fun h => by have := h.1; unfold Sys.running at run; omega)) (claim s t u c o w a r _ b rt f h run H I hc (alike_spoil r no))
/-- the same from Enter on: `j = 0`: at once when Enter is pressed -/
theorem blind_line_bad {r : Real} (T : Sys.Entered b s k name ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) (H : Head b r.disks c u o w a) (I : Is r.cpu (behind Code.loop) c) (hc : r.cpu.code = C) (j q : Nat) (no : ¬ Sandbox.may (Sys.shared s k).read q) :
    ¬ ClaimBlindLine C (peeks j (Sys.n8 s.mem (Sys.CEL + 72) % 4294967296) q (r.disks (Sys.n8 s.mem (Sys.CEL + 72) % 4294967296) q)) := fun claim =>
  peeks_same r j q (line_not_ended T f H I) (claim b s u k name ws c o w a r _ T h f H I hc (alike_spoil r no))
end
end Sand.Bytes
