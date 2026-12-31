-- SPDX-License-Identifier: GPL-2.0-only
import Joined86
/-! # What is true when a command has come to its end
`joined` says that a power cut leaves the old tree or the new one. This would also be true of a program that never writes. Here is the other half: when the process comes to the end of rounds.lean, register 8 says what has happened, and it is so on the disk: 0, the operation is done, and the tree is the one after it; 1 to 6, it was refused, and the partition is as before. That a command comes to its end is not proved. What `run.S` writes on the screen for the number in register 8 is only tested. -/
set_option autoImplicit false
namespace Joined
open Proven.Top X86K Flat
open Box.X64 (Fetch Choice Room go)
open Files (Order Cmd Op done tree wanted)
/-- a command runs, and this round is one of it -/
def Running (t : Sys.State) : Prop := Sys.phase t = 8 ∨ Sys.phase t = 11 ∨ Sys.phase t = 12
/-- **in the next `n` steps in ring 3 the process comes to `stop` for the first time, and then it is `y`** -/
def Reaches (cr3 : Nat) (fetch : Fetch) (c : Nat → Choice) (stop : UInt64) (y : Box.X64.Sys) : Nat → Box.X64.Sys → Prop
  | 0, z => (at_ z = stop) ∧ (z = y)
  | n + 1, z => ((at_ z = stop) ∧ (z = y)) ∨ ((at_ z ≠ stop) ∧ (∃ (t : Box.X64.Sys), (Box.X64.step cr3 fetch (c n) z = some t) ∧ (Reaches cr3 fetch c stop y n t)))
/-- if it comes to `stop` at all, there is such a `y`, and only one -/
theorem reaches_some {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {stop : UInt64} {n : Nat} : ∀ {z : Box.X64.Sys}, Comes cr3 fetch c stop n z → ∃ (y : Box.X64.Sys), Reaches cr3 fetch c stop y n z := by
  induction n with
  | zero => intro z h; exact ⟨z, h, rfl⟩
  | succ n ih =>
    intro z h; by_cases e : at_ z = stop
    · exact ⟨z, .inl ⟨e, rfl⟩⟩
    · rcases h with h | ⟨t, h1, h2⟩
      · exact absurd h e
      · obtain ⟨y, r⟩ := ih h2; exact ⟨y, .inr ⟨e, t, h1, r⟩⟩
theorem reaches_one {cr3 : Nat} {fetch : Fetch} {c : Nat → Choice} {stop : UInt64} {n : Nat} {y y' : Box.X64.Sys} : ∀ {z : Box.X64.Sys}, Reaches cr3 fetch c stop y n z → Reaches cr3 fetch c stop y' n z → y = y' := by
  induction n with
  | zero => intro z h h'; exact h.2.symm.trans h'.2
  | succ n ih =>
    intro z h h'; rcases h with ⟨a, b⟩ | ⟨a, t, b, d⟩ <;> rcases h' with ⟨a', b'⟩ | ⟨a', t', b', d'⟩
    · exact b.symm.trans b'
    · exact absurd a a'
    · exact absurd a' a
    · cases b.symm.trans b'; exact ih d d'
section
variable {E : Carry.Env} {Good : List Order → Prop} {Q : X86KState → List Order → Bool → Prop} {P : List Order → Bool → Prop}
/-- the flat machine comes there, too, and is the same process -/
theorem came_to {p : Box.Places} (hp : Room p) (g : p.Good) {fetch : Fetch} {c : Nat → Choice} {stop : UInt64} {y : Box.X64.Sys} (hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Q s o f → UInt64.ofBitVec s.core.pc.toBitVec = stop) (I : Ints fetch) (n : Nat) :
    ∀ {K : X86KState} {z : Box.X64.Sys} {u : Nat} {h : Nat → UInt64}, Reaches p.tables fetch c stop y n z → Here E Good Q P K u h → Flat.Held p K z → Reads fetch K.code →
      ∃ K' u' h', (at_ y = stop) ∧ Flat.Held p K' y ∧ Keeps K K' ∧ Here E Good Q P K' u' h' := by
  induction n with
  | zero => intro K z u h ⟨a, b⟩ H hz _; subst b; exact ⟨K, u, h, a, hz, ⟨rfl, fun _ => rfl⟩, H⟩
  | succ n ih =>
    intro K z u h r H hz R
    rcases r with ⟨a, b⟩ | ⟨a, t, h1, r⟩
    · subst b; exact ⟨K, u, h, a, hz, ⟨rfl, fun _ => rfl⟩, H⟩
    · obtain ⟨K1, u1, o1, H1, k1, G1⟩ := came_one (c := fun _ => c n) hp g hQ a H hz R I (show go p.tables fetch (fun _ => c n) 1 z = some t by unfold go; rw [h1]; rfl)
      obtain ⟨K2, u2, o2, e, H2, k2, G2⟩ := ih r G1 H1 (by rw [k1.1]; exact R)
      exact ⟨K2, u2, o2, e, H2, k1.trans k2, G2⟩
/-- where no code is, Kraken makes no step -/
theorem no_code {K : X86KState} (h : K.code (UInt64.ofBitVec K.core.pc.toBitVec) = none) (o : Nat → UInt64) (t : Nat) : x86KStep (tuned K o t) = none := by
  have f : x86Fetch K.code (UInt64.ofBitVec K.core.pc.toBitVec) = [] := by
    unfold x86Fetch
    rw [show List.range 16 = 0 :: (List.range 15).map (· + 1) from rfl, List.map_cons, List.takeWhile_cons, show UInt64.ofBitVec K.core.pc.toBitVec + (0 : Nat).toUInt64 = UInt64.ofBitVec K.core.pc.toBitVec from UInt64.add_zero _, h]; rfl
  unfold x86KStep; dsimp only
  rw [show x86Fetch (tuned K o t).code (UInt64.ofBitVec (tuned K o t).core.pc.toBitVec) = [] from f]; rfl
/-- at `stop` it is known how it ended -/
theorem told_here {K : X86KState} {u : Nat} {h : Nat → UInt64} (H : Here E Good Q P K u h) (pc : UInt64.ofBitVec K.core.pc.toBitVec = E.stop) (none' : K.code E.stop = none) (off : E.stop ≠ E.gate) : ∃ (o : Nat → UInt64) (t : Nat) (o1 : List Order) (f : Bool), (Q (tuned K o t) o1 f) ∧ (P o1 f) := by
  obtain ⟨k', lk, o1, f, G, hP⟩ := H 1 h (fun j _ => by rw [Nat.zero_add])
  rcases goes_stuck G (by omega) (no_code (by rw [pc]; exact none') _ _) with q | ⟨_, g, _⟩
  · exact ⟨_, _, o1, f, q, hP⟩
  · exact absurd (pc.symm.trans g) off
end
/-- **what is true on the disk when the process has come to its end with `x` in register 8**; `d0`: the disk when the command began, `d1`: now, `L`: what it has been told between -/
structure Finished (d0 d1 : Nat → List UInt8) (L : List Order) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) (x : UInt64) : Prop where
  /-- 0: the words mean an operation, it was allowed, and the tree is the one after it -/
  done : x = 0 → ∃ (old : List UInt8) (op : Op), (Files.Copied (tree (Carry.view d0 p)) cmd words old) ∧ (wanted old cmd words = .ok op) ∧ (op.legal (tree (Carry.view d0 p))) ∧ (tree (Carry.view d1 p) = op.after (tree (Carry.view d0 p)))
  /-- 1 to 6, the reasons of the library: nothing has changed on the partition -/
  none : x ≠ 0 → x.toNat ≤ 6 → Carry.view d1 p = Carry.view d0 p
  /-- 0: the last order was the flush, so a disk that keeps to `Stop` has all of it on its medium -/
  flushed : x = 0 → ∃ (t : List Order), L = t ++ [.flush]
  /-- if the words mean nothing, the number says why, or that they are too long. For `cp` it can also be the reason of the first name -/
  why : ∀ (u : Files.Unclear), wanted [] cmd words = .error u → cmd ≠ .cp → (x = UInt64.ofNat u.code) ∨ (x = 8)
theorem finished {E : Carry.Env} {d0 d1 : Nat → List UInt8} {p : Sandbox.Space} {cmd : Cmd} {words : List _root_.Text} {K : X86KState} {l o1 : List Order} {f : Bool} (full : ∀ (b : Nat), (d0 b).length = 512) (disk : E.disk = Carry.view d0 p)
    (F : Carry.Final E p.count cmd words K o1 f) (T : Fit E (Carry.Early (Carry.Meant E p.count cmd words)) p d1 l o1 f) : Finished d0 d1 l p cmd words (rg K.core.data 8) := by
  refine ⟨fun z => ?_, fun z s => ?_, fun z => ?_, fun u hu nc => (F.why u hu).2 nc⟩
  · obtain ⟨⟨os, rfl, old, op, C, w, ch⟩, rfl⟩ := F.done z
    rw [disk] at C ch; obtain ⟨a, b⟩ := Files.does p.count _ op os (fun i => full _) ch
    exact ⟨old, op, C, w, a, by rw [(T.clean rfl).2, disk]; exact b⟩
  · obtain ⟨o, rfl⟩ := F.none z s
    rw [(T.clean rfl).2, disk]; rcases o with rfl | ⟨_, rfl⟩ <;> rfl
  · obtain ⟨⟨os, rfl, old, op, _, _, ch⟩, rfl⟩ := F.done z
    rw [disk] at ch; obtain ⟨t, rfl⟩ := Files.settled p.count _ op os (fun i => full _) ch
    exact ⟨(.flush :: t).map (Carry.out p), by rw [(T.clean rfl).1, ← List.cons_append, List.map_append]; rfl⟩
/-- **assumed of record 9 in the last round**: the process comes to `stop` in this run, for the first time, and then register 8 is `x` -/
def Ends (fetch : Fetch) (stop x : UInt64) (a : Nat) (s t : Sys.State) : Prop := a = Sys.PRC 0 → ∃ c n z q y, (Box.X64.Crossed 0 fetch c n z q s t) ∧ (Reaches (Sys.real s.mem + Sys.TAB 0) fetch c stop y n z) ∧ (rg y.cpu 8 = x)
/-- **When a command has come to its end.** The assumptions are those of `joined`; `s`: the command runs, and this is the round in which the process comes to the end of rounds.lean, with `x` in register 8 (`Ends`), `t`: behind this round; `ran`: in it the process has run. Then the disk is as `x` says (`Finished`): for 0 the operation that was typed is done. `none'`: the code that is looked at has nothing at `stop`; so it is in the program that is built (`stop_bare`) -/
theorem joined_ends {X : Sys.Mem → Prop} {L Kr : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {p : Sandbox.Space} {comp : Proven.Top.Alloc.CompiledA} {fetch : Fetch} {E : Carry.Env} {cmd : Cmd} {words : List _root_.Text} {K : X86KState} {b s t : Sys.State} {l l' : List Order} {x : UInt64}
    (hd : d < 4294967296) (fits : p.first + p.count ≤ 2 ^ 64) (range : p.count < 2 ^ 32) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (now : Now X L Kr D d p b)
    (reads : Reads fetch K.code) (ints : Ints fetch) (handed : Carry.Handed E comp (b.disk d) p cmd words K) (begins : Begins fetch E.stop K b) (none' : K.code E.stop = none)
    (r : Line (Nine' fetch E.stop) d b s l) (runs : Running s) (g : Sys.Log (Ends fetch E.stop x) d (Sys.m s.next) s t l') (ran : Sys.phase t = 8) : Finished (b.disk d) (t.disk d) (l ++ l') p cmd words x := by
  have fullE : Files.Full E.disk := by rw [handed.disk]; exact fun i => now.full _
  have G : ∀ (o : Nat → UInt64) (u k : Nat), Carry.Goes E (Carry.Early (Carry.Meant E p.count cmd words)) (Carry.Final E p.count cmd words) (tuned K o u) [] false k := fun o u k => Carry.typed86 (s := tuned K o u) fullE range ⟨handed.room.base, handed.room.own, handed.room.work, handed.room.bare⟩ handed.loaded handed.pc handed.begins handed.given k
  have hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Carry.Final E p.count cmd words s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop := fun s o f F => F.ended
  have off : E.stop ≠ E.gate := by rw [handed.given.stop, handed.given.gate]; decide +kernel
  rcases line hQ handed.first handed.given.many fits hd hX ints now begins handed.room handed.loaded reads (.inl rfl) handed.disk G r with ⟨p19, _⟩ | ⟨W, K0, kc, V⟩
  · unfold Running at runs; omega
  rcases ready hQ handed.first handed.given.many fits hd W V g with ⟨v, u, K1, w', h', e1, a1, k1, H, n9, qu, _⟩ | ⟨p19, _⟩ | ⟨h, _⟩
  rotate_left
  · omega
  · omega
  have pg : Paged v.mem := by
    have := hX _ W.runs.1.inv.more 0 (by decide)
    exact Paged.still ⟨this.1, this.2.1, this.2.2.1⟩ fun i hi => e1 i (by unfold Sys.Fixed Sys.CEL; omega) (by omega) (by unfold Sys.PRC; omega)
  obtain ⟨c, n, z, q, y, X9, R9, rfl⟩ := n9.2.2.1 rfl rfl
  obtain ⟨hs, hg⟩ := Box.X64.places_good (by decide : 0 < 4) pg.1 (Sys.n8_lt _ _) pg.2.1
  obtain ⟨K2, u2, h2, ay, H2, k2, G2⟩ := came_to hs hg hQ ints n R9 H (at_held a1 X9.cpu X9.pc X9.before pg.2.2) (by rw [k1.1]; exact V.reads)
  have p2 : UInt64.ofBitVec K2.core.pc.toBitVec = E.stop := by unfold at_ at ay; rw [H2.pc]; exact ay
  have n2 : K2.code E.stop = none := by rw [k2.1, k1.1, kc]; exact none'
  obtain ⟨o, t2, o1, f, F, T⟩ := told_here G2 p2 n2 off
  have dk : t.disk = v.disk := qu.disk.trans X9.disk
  have r8 : rg y.cpu 8 = rg (tuned K2 o t2).core.data 8 := by rw [← H2.cpu]; rfl
  rw [r8, dk]; exact finished now.full handed.disk F T
/-- the process has come to `stop` in its very first run, and then register 8 is `x` -/
def FirstEnd (fetch : Fetch) (stop : UInt64) (K : X86KState) (b : Sys.State) (x : UInt64) : Prop := FirstRun fetch K b fun c n z => ∃ (y : Box.X64.Sys), (Reaches (Sys.real b.mem + Sys.TAB 0) fetch c stop y n z) ∧ (rg y.cpu 8 = x)
/-- the same if the process comes to its end in its very first run, before it has asked for anything; `x`: register 8 then -/
theorem ends_at_once {p : Sandbox.Space} {d0 : Nat → List UInt8} {comp : Proven.Top.Alloc.CompiledA} {fetch : Fetch} {E : Carry.Env} {cmd : Cmd} {words : List _root_.Text} {K : X86KState} {b : Sys.State} {x : UInt64}
    (full : ∀ (b : Nat), (d0 b).length = 512) (range : p.count < 2 ^ 32) (right : Sys.Right b.mem 0) (reads : Reads fetch K.code) (ints : Ints fetch) (handed : Carry.Handed E comp d0 p cmd words K) (none' : K.code E.stop = none)
    (run : FirstEnd fetch E.stop K b x) : Finished d0 d0 [] p cmd words x := by
  have fullE : Files.Full E.disk := by rw [handed.disk]; exact fun i => full _
  have G : ∀ (o : Nat → UInt64) (u k : Nat), Carry.Goes E (Carry.Early (Carry.Meant E p.count cmd words)) (Carry.Final E p.count cmd words) (tuned K o u) [] false k := fun o u k => Carry.typed86 (s := tuned K o u) fullE range ⟨handed.room.base, handed.room.own, handed.room.work, handed.room.bare⟩ handed.loaded handed.pc handed.begins handed.given k
  have hQ : ∀ (s : X86KState) (o : List Order) (f : Bool), Carry.Final E p.count cmd words s o f → UInt64.ofBitVec s.core.pc.toBitVec = E.stop := fun s o f F => F.ended
  have off : E.stop ≠ E.gate := by rw [handed.given.stop, handed.given.gate]; decide +kernel
  obtain ⟨c, n, z, q, ⟨y, R9, rfl⟩, H, _⟩ := run
  obtain ⟨hs, hg⟩ := Box.X64.places_good (by decide : 0 < 4) right.1 (Sys.n8_lt _ _) right.2.1
  have h0 : Here E (Carry.Early (Carry.Meant E p.count cmd words)) (Carry.Final E p.count cmd words) (Fit E (Carry.Early (Carry.Meant E p.count cmd words)) p d0 []) K 0 (fun _ => 0) := fun k o _ => ⟨k, Nat.le_refl _, [], false, G o 0 k, .inl rfl, fun _ => ⟨rfl, handed.disk.symm⟩, [], rfl, .inl rfl⟩
  obtain ⟨K2, u2, h2, ay, H2, k2, G2⟩ := came_to hs hg hQ ints n R9 h0 H reads
  have p2 : UInt64.ofBitVec K2.core.pc.toBitVec = E.stop := by unfold at_ at ay; rw [H2.pc]; exact ay
  obtain ⟨o, t2, o1, f, F, T⟩ := told_here G2 p2 (by rw [k2.1]; exact none') off
  have r8 : rg y.cpu 8 = rg (tuned K2 o t2).core.data 8 := by rw [← H2.cpu]; rfl
  rw [r8]; exact finished full handed.disk F T
end Joined
