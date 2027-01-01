-- SPDX-License-Identifier: GPL-2.0-only
import One
import Counted
/-! # `serves`: each process that comes back gets its answer
What is left open are the rounds of `sys`, without any machine: `Deal.Rounds` (proofs/Deal.lean), a hypothesis here. From `lap` (proofs/Lap.lean) and `flow_hits` (Hits.lean) comes what the machine does in one round (`one_lap`); the cases of `Served` are then one to three rounds. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
open Level (State Wide Rides)
open Deal (GoesOn NoRing Late Due Fault)
open Sys (phase n8 CEL PRC TAB MEM ROW lay table)
/-! ## What is known of the state at the beginning of a round -/
section
variable {b t : Sys.State}
theorem cells_at (B : Sys.Start b) (r : Sys.Rounds b t) : ((Sys.g t.next 14).toNat = n8 t.mem (CEL + 112)) ∧ (n8 t.mem (CEL + 112) ≤ 3) ∧ ((Sys.g t.next 4).toNat = phase t) ∧ ((Sys.g t.next 9).toNat = n8 t.mem (CEL + 72)) := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  exact ⟨Sys.cell G 14 (by decide), G.inv.who, Sys.cell G 4 (by decide), Sys.cell G 9 (by decide)⟩
/-- `rg_kept` (Asking.lean) for each process -/
theorem rg_any (B : Sys.Start b) (r : Sys.Rounds b t) (f : phase t = 8 ∨ phase t = 12) (k : UInt64) (hk : k.toNat < 58) : (Sys.rg t.next k).toNat = Sys.kept t.mem (n8 t.mem (CEL + 112)) k.toNat := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  generalize hj : n8 t.mem (CEL + 112) = j
  have e : (512 + 8 * k).toNat = 512 + 8 * k.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have sh : Sys.shows (n8 t.mem (CEL + 32)) (n8 t.mem (CEL + 112)) = (PRC j + 832, 472) := by rw [hj]; unfold Sys.shows; exact if_pos f
  unfold Sys.rg Sys.kept; rw [Sys.l8_look _ _ (by omega), e]
  refine Sys.n8_congr fun i hi => ?_
  have := G.shown (8 * k.toNat + i) (by rw [sh]; show _ < 472; omega); rw [sh] at this
  rw [show 512 + 8 * k.toNat + i = 512 + (8 * k.toNat + i) by omega, this]; congr 1; show PRC j + 832 + (8 * k.toNat + i) = _; omega
end
/-! ## One round on the run -/
section
variable [Pr : Progs] [B : Boots] {X : Type _}
variable {P : X → State MachineData → State MachineData} {phys : Nat} {src : Nat → List UInt8} {comp : Nat → CompiledA} {N : Nat → Real → Real → Prop} {s : X86KState} {d : Disks} {p : Nat → Real}
theorem Believed.endless (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) : Endless s.code p :=
  ⟨fun k => A.next ((R (k + 1)).2 k (Nat.lt_succ_self k)), fun k => codes (by rw [(R k).1]) (A.path (R k)) k (Nat.le_refl k)⟩
/-- a process has come back: by a trap out of ring 3 that does not stop the machine -/
theorem Believed.came (A : Believed P phys src comp N s) {b t : Sys.State} {e : Disks} {c : Cpu} (H : Turn b t e c) (f : phase t = 8) : let j := n8 t.mem (CEL + 112); (Sys.kept t.mem j 21 % 4 = 3) ∧ (Sys.kept t.mem j 18 < 256) ∧ (Sys.kept t.mem j 18 ≠ 2) ∧ (Sys.kept t.mem j 18 ≠ 8) ∧ (Sys.kept t.mem j 18 ≠ 18) := by
  obtain ⟨i, v, u, hi, e, q, _, Q⟩ := H.back f
  obtain ⟨j, hj, ej, Rt, rg, _⟩ := q.1 rfl
  obtain rfl : i = j := by unfold Sys.PRC at ej; omega
  obtain ⟨h1, h2, h3⟩ := Level.rides_why A.own A.wide (A.ring _ _ _ _ rg) hj rfl Rt
  have k : ∀ (x : Nat), x < 24 → Sys.kept t.mem i x = Sys.kept u.mem i x := fun x hx => Sys.n8_same fun a h1 h2 => Q.mem a (.inr (.inr (.inl (by unfold Sys.PRC at h1 h2; omega))))
  dsimp only; rw [e, k 21 (by decide), k 18 (by decide)]; unfold Level.stops at h3
  have h3 := of_decide_eq_false h3; exact ⟨h1, h2, by omega, by omega, by omega⟩
/-- where a piece of our code stands follows from its length -/
theorem where_is {s : X86KState} {x : _root_.Code.Ins} {l : List _root_.Code.Ins} {c : Cpu} (I : Is s (x :: l) c) : ((all.drop (all.length - (l.length + 1))).head?.map fun q => Int64.ofNat q.1) = some s.core.pc := by
  obtain ⟨pre, p, h1, h2⟩ := I.code
  have ln : ∀ (l : List _root_.Code.Ins) (p : Nat), (_root_.Code.places p l).length = l.length := fun l => by induction l with | nil => intro p; rfl | cons x l ih => intro p; rw [_root_.Code.places, List.length_cons, List.length_cons, ih]
  rw [h1, List.length_append, ln, List.length_cons, Nat.add_sub_cancel, List.drop_left, _root_.Code.places, h2]; rfl
def spotOf (l : List _root_.Code.Ins) : Option Int64 := (all.drop (all.length - l.length)).head?.map fun q => Int64.ofNat q.1
theorem far_apart : ((behind Code.loop).head?.isSome) ∧ ((behind Code.stop).head?.isSome) ∧ ((behind Code.dead).head?.isSome) ∧ (spotOf (behind Code.loop) ≠ spotOf (behind Code.stop)) ∧ (spotOf (behind Code.loop) ≠ spotOf (behind Code.dead)) := by decide +kernel
theorem spot_is {s : X86KState} {l : List _root_.Code.Ins} {c : Cpu} (I : Is s l c) (h : l.head?.isSome) : spotOf l = some s.core.pc := by
  cases l with
  | nil => cases h
  | cons x l => exact where_is I
/-- what comes of one round, at step `e`: process `i` is about to go on, and `o` are the records before that; or the next round begins; or the machine has stopped, and why -/
inductive Lapped (src : Nat → List UInt8) (comp : Nat → CompiledA) (L : Prop) (b t : Sys.State) (fails gone later : Prop) (K : Nat → Prop) (W : Prop) (r : Real) : Prop
  | ring (i : Nat) (v : Sys.State) (o w : List UInt8) (l : List Files.Order) : i < 4 → Enters i v r → Sys.m t.next = o ++ w → o.length % 16 = 0 → (Base.nat4 w 12 = 9 ∧ Base.nat4 w 0 = PRC i) → Sys.Heeds fails (n8 t.mem (CEL + 72)) o t v l → later → Lapped src comp L b t fails gone later K W r
  | turn (t' : Sys.State) (l : List Files.Order) : Sys.Round t t' → Stands b t' r → (t'.disk = r.disks) → Sys.Heeds fails (n8 t.mem (CEL + 72)) (Sys.m t.next) t t' l → (∃ (P : Nat → Prop), Sys.Hears P K W (Sys.m t.next) t t') → Lapped src comp L b t fails gone later K W r
  | stop : Bytes.Stopped r → ((L ∧ fails) ∨ gone ∨ Full src comp r) → (phase t ≠ 8 ∧ phase t ≠ 12 → r.disks = t.disk) → Lapped src comp L b t fails gone later K W r
/-- **one round of `sys`** that gives only records that the base takes -/
theorem Believed.lap_on (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) {L : Prop} {m : Nat} {b t : Sys.State} (S : Sys.Start b) (T : Stands b t (p m)) (set : Sys.Sprung.Settled t)
    (sz : Sys.Takes.Sized L t.next 1 (Sys.m t.next)) (go : Sys.Takes.Goes9 L t.next (Sys.m t.next)) :
    (n8 t.mem (CEL + 72) < 600) ∧ (∃ (e : Nat), (m ≤ e) ∧ (Lapped src comp L b t (Failed p m e) (Gone p (n8 t.mem (CEL + 72)) m e) (Later src comp p (n8 t.mem (CEL + 72)) b e) (Struck p m e) (Rested p m e) (p e))) := by
  obtain ⟨c, H, I⟩ := T
  have E := A.endless R
  obtain ⟨_, _, _, c9⟩ := cells_at S H.rounds
  obtain ⟨few, wh⟩ := H.ours set
  have low : Firm.disks ≤ 600 := H.home.few
  refine ⟨by omega, ?_⟩
  letI Z : Hist := ⟨False, fun _ => False, fun _ => False, fun _ => False, False⟩
  have ne : Sys.m t.next ≠ [] := by
    rcases sys_long S H.rounds with l | ⟨q, l⟩
    · intro e; rw [e] at l; simp at l
    · rw [l]; unfold Sys.halt; rw [Sys.rcd_eq]; intro e; have := congrArg List.length e; rw [List.length_append, Sys.enc_length] at this; simp at this
  have here : (⟨view c.mem, (p m).disks, t.next⟩ : Sys.State) = t := (Sys.after_nil (Q := fun v => v = t) rfl) _ H.done
  have F := lap (L := L) (o0 := []) (u := t) S A.box c9 few wh (Sys.m t.next).length (by omega) ne sz H (by rw [here]; exact .nil t) (by rw [here]; exact .nil t)
  obtain ⟨e, Z', l', c', h1, le, h2, h3⟩ := flow_hits A.programs A.away E m F m (Nat.le_refl m) ⟨False.elim, fun _ => False.elim, fun _ => False.elim, fun _ => False.elim, False.elim⟩ I rfl
  rcases h2 with ⟨i, o, w, l, a, c0, hi, ⟨r0, r1, r2, r3, r4⟩, h4, h5, ⟨k9, ka, kb⟩, h6, H0, P0⟩ | ⟨y, o, l, rfl, h4, h0, h5, h5', h6⟩ | ⟨_, _, h4, h5, h6⟩
  · -- one step more: the jump to around.S
    have back := flow_hits A.programs A.away E e (Z := ⟨False, fun _ => False, fun _ => False, fun _ => False, False⟩) (returns (Z := ⟨False, fun _ => False, fun _ => False, fun _ => False, False⟩) S A.box sz go c9 few wh H0 hi k9 ka kb P0) e (Nat.le_refl e) ⟨False.elim, fun _ => False.elim, fun _ => False.elim, fun _ => False.elim, False.elim⟩ h3 rfl
    subst r0
    obtain ⟨s', q1, q2, L, _⟩ := to_far h3 (E.code e) r2 (by decide +kernel)
    obtain ⟨g2, g3, g4⟩ := one_step A.away E q1
    have L' : Like c' (cpuOf (p (e + 1)).cpu) := by rw [g2]; exact L
    have mm : memOf (p (e + 1)).cpu = c'.mem := L'.mem.symm
    have pb : pcOf (p (e + 1)).cpu = B.boss := by rw [g2]; exact q2.trans r1
    have rg1 : (cpuOf (p (e + 1)).cpu).reg 1 = UInt64.ofNat (Code.W + PRC i) := (L'.reg 1 (by decide)).symm.trans r3
    refine ⟨e + 1, by omega, .ring i ⟨view c'.mem, (p e).disks, t.next⟩ o w l hi ⟨pb, ⟨rg1, (L'.reg 2 (by decide)).symm.trans r4, ?_, ?_⟩, by rw [mm], g3.symm⟩ h4 h5 ⟨k9, ka⟩ (h6.later (le.trans (so_le p m (Nat.le_succ e))).1) fun i' v E1 => ?_⟩
    · unfold Sys.PRC Code.OWN; omega
    · unfold Sys.TAB Code.OWN; omega
    · -- and it comes back
      obtain ⟨e', Z2, l2, c2, h7, le2, h8, h9⟩ := back
      have ei : i' = i := by
        have q := congrArg UInt64.toNat (E1.2.1.1.symm.trans rg1); rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at q; have q3 := E1.2.1.2.2.1; have w : Code.W = 2382364672 := rfl; have ow : Code.OWN = 33554432 := rfl
        unfold Sys.PRC at q q3; rw [w] at q; rw [ow] at q3; omega
      have em : v.mem = view c0.mem := by rw [E1.2.2.1, mm]; exact P0.view
      have ed : v.disk = (p e).disks := E1.2.2.2.trans g3
      have far : spotOf (.jr 14 :: (.lab 224 :: behind 224)) ≠ spotOf (behind Code.loop) ∧ spotOf (.jr 14 :: (.lab 224 :: behind 224)) ≠ spotOf (behind Code.stop) ∧ spotOf (.jr 14 :: (.lab 224 :: behind 224)) ≠ spotOf (behind Code.dead) := by decide +kernel
      have later : (Bytes.Stopped (p e') ∨ ∃ (c : Cpu), Is (p e').cpu (behind Code.loop) c) → e + 1 < e' := fun q => by
        have n0 : e' ≠ e := fun z => by
          subst z; have s0 := spot_is h3 rfl
          rcases q with ⟨l, c, ⟨rfl | rfl, _⟩, I⟩ | ⟨c, I⟩
          · exact far.2.1 (s0.trans (spot_is I far_apart.2.1).symm)
          · exact far.2.2 (s0.trans (spot_is I far_apart.2.2.1).symm)
          · exact far.1 (s0.trans (spot_is I far_apart.1).symm)
        have n1 : e' ≠ e + 1 := fun z => by
          subst z; rcases q with q | ⟨c, I⟩
          · exact E1.not_stopped (by rw [E.code]; exact A.away) q
          · exact E1.no_code (by rw [E.code]; exact A.away) heads.1 I
        omega
      subst ei
      rcases h8 with ⟨rfl, t', T', h10⟩ | ⟨h10, h11⟩
      · exact ⟨e', later (.inr ⟨c2, h9⟩), .inl ⟨t', ⟨c2, T', h9⟩, by rw [em, ed]; exact h10⟩⟩
      · have st : Bytes.Stopped (p e') := ⟨l2, c2, h10, h9⟩
        refine ⟨e', later (.inl st), .inr ⟨st, ?_⟩⟩
        rcases h11 with h11 | h11 | ⟨k, n, k1, k2, k3, k4⟩
        · exact h11.1.elim
        · obtain ⟨x, x1, x2, x3, x4⟩ := le2.2.1 _ h11
          refine .inl ⟨x, ?_, x2, x3, x4⟩
          rcases Nat.lt_or_eq_of_le x1 with y | y
          · exact y
          · subst y; exact absurd (x3.elim (fun q => q.1) fun q => q.1) g4
        · rw [← h9.mem] at k3 k4; exact .inr ⟨k, n, k1, k2, k3, A.poor k k1 _ (by rw [Base.slice_len]; exact k2) k4⟩
  · rw [List.nil_append] at h0; rw [← h0] at h5 h5'; exact ⟨e, h1, .turn _ l h4 ⟨c', h6, h3⟩ rfl (h5.later le.1) ⟨_, h5'.later (fun _ h => h) le.2.2.2.1 le.2.2.2.2⟩⟩
  · refine ⟨e, h1, .stop ⟨l', c', h4, h3⟩ ?_ fun f => quiet_at S H.rounds h6 f⟩
    rcases h5 with h5 | h5 | ⟨k, n, h6, h7, h8, h9⟩
    · exact .inl ⟨h5.1, le.1 h5.2⟩
    · exact .inr (.inl (le.2.1 _ h5))
    · rw [← h3.mem] at h8 h9; exact .inr (.inr ⟨k, n, h6, h7, h8, A.poor k h6 _ (by rw [Base.slice_len]; exact h7) h9⟩)
/-- **one round while a command runs** -/
theorem Believed.one_lap (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) {m : Nat} {b t : Sys.State} (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t)) :
    (Sys.Takes.Sized False t.next 1 (Sys.m t.next)) ∧ (n8 t.mem (CEL + 72) < 600) ∧ (∃ (e : Nat), (m ≤ e) ∧ (Lapped src comp False b t (Failed p m e) (Gone p (n8 t.mem (CEL + 72)) m e) (Later src comp p (n8 t.mem (CEL + 72)) b e) (Struck p m e) (Rested p m e) (p e))) := by
  obtain ⟨c, H, I⟩ := id T
  obtain ⟨c14, l14, c4, c9⟩ := cells_at S H.rounds
  have cm : (Sys.g t.next 4).toNat = 8 → Sys.Takes.Came t.next := fun f8 => by
    rw [c4] at f8; obtain ⟨h1, h2, h3, h4, h5⟩ := A.came H f8
    have k := fun (k : UInt64) hk => rg_any S H.rounds (.inl f8) k hk
    unfold Sys.Takes.Came; rw [k 21 (by decide), k 18 (by decide)]; exact ⟨h1, h2, h3, h4, h5⟩
  have sz : Sys.Takes.Sized False t.next 1 (Sys.m t.next) := Sys.Takes.run_sized (by rw [c14]; exact l14) (by rw [c4]; exact f) cm
  have set : Sys.Sprung.Settled t := .inr (by unfold Sys.starting; unfold Sys.running at f; omega)
  exact ⟨sz, A.lap_on R S T set sz (Sys.Takes.run_goes (by rw [c14]; exact l14) (by rw [c4]; exact f) cm)⟩
/-- a machine that has stopped is not at the head of the loop -/
theorem not_both {r : Real} {c : Cpu} (S : Bytes.Stopped r) (I : Is r.cpu (behind Code.loop) c) : False := by
  obtain ⟨l, c', ⟨o, _⟩, I'⟩ := S; obtain ⟨a1, a2, a3, a4, a5⟩ := far_apart
  rcases o with rfl | rfl
  · exact a4 ((spot_is I a1).trans (spot_is I' a2).symm)
  · exact a5 ((spot_is I a1).trans (spot_is I' a3).symm)
/-! ## The same, with what `Deal.Rounds` says of the round -/
variable {b t : Sys.State} {m : Nat}
/-- process `i` goes on in this round: at step `e` it does, or the machine has stopped -/
theorem Believed.goes_on (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t)) {i : Nat} (hi : i < 4) {post : Prop → Sys.State → Prop} (g : GoesOn t i post) :
    ∃ (e : Nat), (m < e) ∧ ((∃ (v : Sys.State), (Enters i v (p e)) ∧ (post (Failed p m e) v) ∧ (Later src comp p (n8 t.mem (CEL + 72)) b e)) ∨ ((Bytes.Stopped (p e)) ∧ (Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)))) := by
  obtain ⟨sz, low, e, h1, h2⟩ := A.one_lap R S T f
  obtain ⟨o, c, g1, g2, g3⟩ := g; rw [List.append_assoc] at g1; rw [Nat.mod_eq_of_lt (by omega)] at g3
  obtain ⟨k1, k2⟩ := enc_nine i hi c
  have E := A.endless R
  have ne : ∀ {r : Real}, p e = r → (Bytes.Stopped r ∨ (∃ i v, Enters i v r)) → m < e := fun {r} er q => by
    rcases Nat.lt_or_eq_of_le h1 with l | l
    · exact l
    · obtain ⟨c1, _, I1⟩ := T; have cd := E.code e; rw [← er, ← l] at q; rw [← l] at cd
      rcases q with q | ⟨i, v, q⟩
      · exact (not_both q I1).elim
      · exact absurd I1 (q.no_code (by rw [cd]; exact A.away) heads.1)
  rcases h2 with ⟨i', v, o', w, l, hi', E1, h4, h5, ⟨k9, ka⟩, h6, h7⟩ | ⟨t', l, _, _, _, h6, _⟩ | ⟨h4, h5, h6⟩
  · obtain ⟨rfl, rfl⟩ := one_nine (h4 ▸ sz) (h4.symm.trans g1) h5 g2 k9 k1
    obtain rfl : i' = i := by have := ka.symm.trans k2; unfold Sys.PRC at this; omega
    exact ⟨e, ne rfl (.inr ⟨_, _, E1⟩), .inl ⟨v, E1, g3 _ _ _ h6, h7⟩⟩
  · exact absurd k1 (heeds_none h6 _ _ g1 g2)
  · exact ⟨e, ne rfl (.inl h4), .inr ⟨h4, h5.resolve_left fun q => q.1⟩⟩
theorem Stands.same {r : Real} (T : Stands b t r) : (t.mem = view (memOf r.cpu)) ∧ (t.disk = r.disks) ∧ (Sys.Rounds b t) := by
  obtain ⟨c, H, I⟩ := T
  have here : (⟨view c.mem, r.disks, t.next⟩ : Sys.State) = t := (Sys.after_nil (Q := fun v => v = t) rfl) _ H.done
  rw [I.mem, ← here]; exact ⟨rfl, rfl, by rw [here]; exact H.rounds⟩
/-- behind a look for a key: what it has found, the firmware has reported -/
def Heard (p : Nat → Real) (m e : Nat) (t : Sys.State) : Prop := (phase t = 11 ∨ phase t = 12) → Struck p m e (n8 t.mem (CEL + 16))
/-- no process goes on in this round: the next round begins, or the machine has stopped -/
theorem Believed.next_round (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t)) (g : NoRing t) :
    ∃ (e : Nat), (m ≤ e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (t'.disk = (p e).disks) ∧ (Heard p m e t') ∧ (Deal.Looks t 1 → Rested p m e)) ∨ ((Bytes.Stopped (p e)) ∧ (Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)))) := by
  obtain ⟨_, _, e, h1, h2⟩ := A.one_lap R S T f
  rcases h2 with ⟨i', v, o', w, l, hi', E1, h4, h5, ⟨k9, _⟩, h6, _⟩ | ⟨t', l, h3, h4, h5, _, P, hh⟩ | ⟨h4, h5, h6⟩
  · obtain ⟨l1, g1, g2⟩ := g; obtain ⟨a1, a2, q1, q2, q3⟩ := flat_cut l1 o' w (g1.symm.trans h4) h5
    cases a2 with
    | nil => rw [q3] at k9; exact absurd k9 (by decide)
    | cons x a2 =>
      have h : w.take 16 = Sys.enc x := by rw [q3, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
      obtain ⟨_, _, _, a3⟩ := nat4_enc h
      exact absurd (a3.symm.trans k9) (g2 x (by rw [q1]; simp))
  · exact ⟨e, h1, .inl ⟨t', h3, h4, h5, Sys.hears_12 S T.same.2.2 hh, fun ⟨_, _, _, _, hn, e⟩ => by rw [e] at hh; exact (Sys.hears_look (by omega) hh).2 (by decide)⟩⟩
  · exact ⟨e, h1, .inr ⟨h4, h5.resolve_left fun q => q.1⟩⟩
/-- the same for the rounds between Enter and the first step of the program, in which `sys` reads blocks of its own: there an error of the disk stops the machine, too -/
theorem Believed.quiet_round (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (set : Sys.Sprung.Settled t) (sz : Sys.Takes.Sized True t.next 0 (Sys.m t.next)) :
    ∃ (e : Nat), (m ≤ e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (t'.disk = (p e).disks)) ∨ ((Bytes.Stopped (p e)) ∧ (Failed p m e ∨ Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)) ∧ (phase t ≠ 8 ∧ phase t ≠ 12 → (p e).disks = t.disk))) := by
  obtain ⟨_, e, h1, h2⟩ := A.lap_on R S T set sz.more (.inl sz)
  rcases h2 with ⟨i', v, o', w, l, hi', E1, h4, h5, ⟨k9, _⟩, h6, _⟩ | ⟨t', l, h3, h4, h5, _, _⟩ | ⟨h4, h5, h6⟩
  · obtain ⟨l1, g1, fit, ct⟩ := sz; obtain ⟨a1, a2, q1, q2, q3⟩ := flat_cut l1 o' w (g1.symm.trans h4) h5
    obtain ⟨x, l3, z1, z2⟩ := kind_of q3 k9 fun y h => (fit y (by rw [q1]; exact List.mem_append_right _ h)).1.2.1
    rw [q1, z1, List.countP_append, List.countP_cons] at ct; simp [z2] at ct
  · exact ⟨e, h1, .inl ⟨t', h3, h4, h5⟩⟩
  · exact ⟨e, h1, .inr ⟨h4, h5.imp (fun q => q.2) id, h6⟩⟩
/-! ## What stays from one round to the next -/
/-- while a command runs our disk stays the same one -/
theorem nine {t' : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (f : Sys.running (phase t)) (h : Sys.Round t t') : n8 t'.mem (CEL + 72) = n8 t.mem (CEL + 72) := by
  have g := Sys.always r S; have no : ¬ Sys.starting (phase t) := by unfold Sys.starting; unfold Sys.running at f; omega
  cases g with
  | runs d L G => exact (Sys.run_stage (fun m h => Sys.right_of S.2.2.2 rfl S.2.2.1 m h.1) G _ h).inv.ours.trans G.inv.ours.symm
  | begins G => exact (by assumption : n8 t.mem (CEL + 32) = 0) |> fun e => absurd (.inl e) no
  | first d G f0 => exact absurd (by rw [show phase t = _ from f0]; unfold Sys.starting; decide) no
  | tables d i hi G f0 => exact absurd (by rw [show phase t = _ from f0]; unfold Sys.starting; decide) no
  | gates d G f0 => exact absurd (by rw [show phase t = _ from f0]; unfold Sys.starting; decide) no
  | search d G f0 => rcases f0 with f0 | f0 <;> exact absurd (by rw [show phase t = _ from f0]; unfold Sys.starting; decide) no
  | mark d G f0 => exact absurd (by rw [show phase t = _ from f0]; unfold Sys.starting; decide) no
  | limits d G f0 => exact absurd (by rw [show phase t = _ from f0]; unfold Sys.starting; decide) no
/-- a block has 512 bytes, and keeps them -/
def Full512 (d : Disks) : Prop := ∀ (i q : Nat), (d i q).length = 512
theorem gate_512 {S : Scope} {r r' : Real} (a : (Asks S.may S.put (cpuOf r.cpu)) ∨ (True ∧ Wants (cpuOf r.cpu))) (G : Gate r r') (h : Full512 r.disks) : Full512 r'.disks := by
  have same : r'.disks = r.disks → Full512 r'.disks := fun e => by rw [e]; exact h
  have R := G.reply; rcases a with a | a
  · cases a with
    | read i q h1 h2 _ => exact same (R.read i q h1 h2).1
    | write i q h1 h2 h3 => exact fun e b => (R.write i q h1 h2).2.2.2 e b (h e b)
    | handle x h1 h2 h3 => exact same (R.handle x h1 h2 h3).1
    | copy x n h1 h2 h3 h4 => exact same (R.copy x n h1 h2 h3 h4).1
    | give a b n h1 h2 h3 h4 h5 h6 h7 => exact same (R.give a b n h1 h2 h3 h4 h5 h6 h7).1
    | wait h1 _ _ h4 => exact same (R.wait h1 h4).1
    | stroke h1 h2 h3 => exact same (R.stroke h1 h2 h3).1
    | stall h1 h2 => exact same (R.stall h1 h2).1
    | say h1 h2 => exact same (R.say h1 h2).1
    | colour h1 h2 => exact same (R.colour h1 h2).1
    | flush n l h1 h2 h3 => exact same (R.flush n l h1 h2 h3).1
    | forward n h1 h2 => exact same (R.forward n h1 h2).1
  · exact same (G.still a.2)
theorem Believed.blocks (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (h : Full512 d) : ∀ (k : Nat), Full512 (p k).disks
  | 0 => by rw [(R 0).1]; exact h
  | k + 1 => by
    have ih := A.blocks R h k
    have al := (one_never A d k p (R k)).1
    have N := (A.endless R).next k; have cd := (A.endless R).code k
    generalize p (k + 1) = r' at N ⊢; generalize p k = r at N cd ih al ⊢
    cases N with
    | instr _ => exact ih
    | gate g G =>
      rcases al with ⟨s', e⟩ | ⟨_, a⟩ | ⟨g', _⟩ | g'
      · have := no_step (by rw [g, cd]; exact A.away.gate); rw [this] at e; cases e
      · exact gate_512 a G ih
      · exact absurd (g.symm.trans g') A.away.one
      · exact absurd (g.symm.trans g') A.away.two
    | enter _ _ => exact ih
    | begun _ _ => exact ih
/-- what has not changed for a process reads the same -/
theorem kept_quiet {t1 : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {k : Nat} (hk : k < 24) : Sys.kept t1.mem j k = Sys.kept t.mem j k :=
  Sys.n8_same fun a h1 h2 => Q.mem a (.inr (.inr (.inl (by unfold Sys.PRC at h1 h2; omega))))
theorem row_quiet {t1 : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) : table t1.mem (ROW j) = table t.mem (ROW j) := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r S).good
  exact ((Sys.table_congr (m := t.mem) (m' := t1.mem) (a := ROW j) (a' := ROW j) (fun i hi => (Q.mem _ (.inr (.inr (.inl (by unfold Sys.ROW Sys.PRC; omega))))).symm) (G.inv.rows j (by omega)).1).1).symm
theorem word_quiet {t1 : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) : Sys.rightsOf t1.mem j = Sys.rightsOf t.mem j := by
  unfold Sys.rightsOf Sys.rightsIn; rw [row_quiet S r Q hj, Sys.n8_congr (m := t1.mem) (m' := t.mem) (a := Sys.WORD j) (a' := Sys.WORD j) fun i hi => Q.mem _ (.inr (.inr (.inl (by unfold Sys.WORD Sys.PRC; omega))))]
theorem its_lies {w : Bool} {j a n i : Nat} (h : Deal.Its w a n) (hi : i < n) : MEM j ≤ lay j a + i ∧ lay j a + i < MEM j + 0x4000000 := by
  unfold Deal.Its at h; unfold Sys.lay; unfold Sys.MEM; split
  · omega
  split
  · omega
  split <;> omega
theorem slice_quiet {t1 : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {w : Bool} {a n : Nat} (h : Deal.Its w a n) : Sys.slice t1.mem (lay j a) n = Sys.slice t.mem (lay j a) n :=
  Sys.slice_ext fun i hi => Q.mem _ (by have := its_lies (j := j) h hi; unfold Sys.Fixed; unfold Sys.MEM at this; omega)
theorem says_quiet {t1 v : Sys.State} (Q : Sys.Quiet t t1) {j x : Nat} {but : Nat → Prop} (h : Deal.Says j t1 v x but) : Deal.Says j t v x but := ⟨h.1, fun i f a b => (h.2 i f a b).trans (Q.mem i f)⟩
/-- the cells of `keys:` are the same, so the same keys are kept, and the same process may wait -/
theorem lay_same {t1 : Sys.State} (K : Deal.Same28 t t1) (k : Nat) : Deal.Lay t1.mem k ↔ Deal.Lay t.mem k := by
  have e : ∀ (i : Nat), i < 8 → n8 t1.mem (CEL + 256 + 8 * i) = n8 t.mem (CEL + 256 + 8 * i) := fun i hi => Sys.n8_congr fun a ha => K _ (by omega) (by omega)
  exact ⟨fun ⟨i, h, q⟩ => ⟨i, h, (e i h).symm.trans q⟩, fun ⟨i, h, q⟩ => ⟨i, h, (e i h).trans q⟩⟩
theorem taken_same {t1 : Sys.State} {m : Sys.Mem} {k : Nat} (K : Deal.Same28 t t1) (h : Deal.Taken t1.mem m k) : Deal.Taken t.mem m k := by
  obtain ⟨i, a, b, c⟩ := h; exact ⟨i, a, (Sys.n8_congr fun x hx => (K _ (by omega) (by omega)).symm).trans b, c⟩
theorem may_same {t1 : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) : Deal.MayWait t1.mem j ↔ Deal.MayWait t.mem j := by
  unfold Deal.MayWait; rw [word_quiet S r Q hj, kept_quiet Q hj (k := 7) (by decide)]
theorem hands_quiet {t1 v : Sys.State} (Q : Sys.Quiet t t1) {j k : Nat} (h : Deal.Hands j t1 v k) : Deal.Hands j t v k := ⟨h.1, h.2.1, fun i f a b => (h.2.2 i f a b).trans (Q.mem i f)⟩
/-- an answer to what `sys` sees after it has looked for a key is one to what it saw before -/
theorem right_quiet {t1 v : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) (K : Deal.Same28 t t1) {fails silent : Prop} {found : Nat → Prop} {D : Nat} (h : Deal.Right fails found silent D j t1 v) : Deal.Right fails found silent D j t v := by
  have k0 := kept_quiet Q hj (k := 0) (by decide); have k6 := kept_quiet Q hj (k := 6) (by decide); have k7 := kept_quiet Q hj (k := 7) (by decide); have tb := row_quiet S r Q hj
  obtain ⟨h1, h2, h3, h4, h5, h7, h6⟩ := h; rw [k0, k6, k7, tb] at h1 h2 h3; rw [k0, k6, k7] at h4 h6; rw [k0, tb] at h5; rw [k0, may_same S r Q hj, word_quiet S r Q hj] at h7; rw [Q.disk] at h1 h2 h3 h4 h5 h6 h7
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun a => ?_, fun a b c => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨q, w⟩ := h1 a b c; exact ⟨q, w.imp (fun w => ⟨says_quiet Q w.1, w.2⟩) fun w => ⟨w.1, says_quiet Q w.2.1, w.2.2⟩⟩
  · obtain ⟨q, w⟩ := h2 a b c; rw [slice_quiet Q hj c] at w; exact ⟨q, w.imp (fun w => ⟨says_quiet Q w.1, w.2⟩) fun w => ⟨w.1, says_quiet Q w.2⟩⟩
  · obtain ⟨q, w⟩ := h3 a; exact ⟨q, says_quiet Q w⟩
  · obtain ⟨q, w⟩ := h4 a b c; exact ⟨q, says_quiet Q w⟩
  · obtain ⟨q, w⟩ := h5 a; refine ⟨q, ?_⟩; split at w
    · rename_i e; rw [if_pos e]; exact says_quiet Q w
    · rename_i e; rw [if_neg e]; exact w.imp (says_quiet Q) (says_quiet Q)
  · obtain ⟨q, w1, w2⟩ := h7 a
    exact ⟨q, fun M => (w1 M).imp (fun ⟨k, n, l, h⟩ => ⟨k, n, l.imp (taken_same K) id, hands_quiet Q h⟩) fun ⟨l, h⟩ => ⟨l, says_quiet Q h⟩, fun M => says_quiet Q (w2 M)⟩
  · obtain ⟨q, e, a1, a2, w⟩ := h6 a; exact ⟨q, e, a1, a2, says_quiet Q w⟩
theorem asked_quiet {t1 : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {code c input n : Nat} {q : Sandbox.Rights} : Deal.Asked j t1.mem code c input n q ↔ Deal.Asked j t.mem code c input n q := by
  have k7 := kept_quiet Q hj (k := 7) (by decide)
  have same : Deal.Its false (Sys.kept t.mem j 7) 312 → ∀ (i : Nat), i < 312 → t1.mem (lay j (Sys.kept t.mem j 7) + i) = t.mem (lay j (Sys.kept t.mem j 7) + i) := fun h i hi => Q.mem _ (by have := its_lies (j := j) h hi; unfold Sys.Fixed; unfold Sys.MEM at this; omega)
  constructor
  · rintro ⟨h1, h2, h3, h5, h4⟩; rw [k7] at h1 h2 h3 h4 h5; have e := same h1
    have cell : ∀ (x : Nat), x + 8 ≤ 312 → n8 t1.mem (lay j (Sys.kept t.mem j 7) + x) = n8 t.mem (lay j (Sys.kept t.mem j 7) + x) := fun x hx => Sys.n8_congr fun i hi => by rw [Nat.add_assoc]; exact e (x + i) (by omega)
    obtain ⟨w1, w2⟩ := Sys.table_congr (m := t1.mem) (m' := t.mem) (fun i hi => by rw [Nat.add_assoc]; exact e (32 + i) (by omega)) h3
    have wd := cell 304 (by omega)
    refine ⟨h1, ⟨?_, ?_, ?_, ?_⟩, w2, wd ▸ h5, ?_⟩
    · rw [← h2.1]; exact (cell 0 (by omega)).symm
    · rw [← h2.2.1]; exact (cell 8 (by omega)).symm
    · rw [← h2.2.2.1]; exact (cell 16 (by omega)).symm
    · rw [← h2.2.2.2]; exact (cell 24 (by omega)).symm
    · rw [← h4]; unfold Sys.rightsIn; rw [w1, wd]
  · rintro ⟨h1, h2, h3, h5, h4⟩; have e := same h1
    have cell : ∀ (x : Nat), x + 8 ≤ 312 → n8 t1.mem (lay j (Sys.kept t.mem j 7) + x) = n8 t.mem (lay j (Sys.kept t.mem j 7) + x) := fun x hx => Sys.n8_congr fun i hi => by rw [Nat.add_assoc]; exact e (x + i) (by omega)
    obtain ⟨w1, w2⟩ := Sys.table_congr (m := t.mem) (m' := t1.mem) (fun i hi => by rw [Nat.add_assoc]; exact (e (32 + i) (by omega)).symm) h3
    have wd := cell 304 (by omega)
    refine ⟨by rw [k7]; exact h1, ?_, by rw [k7]; exact w2, by rw [k7, wd]; exact h5, by rw [k7, ← h4]; unfold Sys.rightsIn; rw [w1, wd]⟩
    rw [k7]; exact ⟨(cell 0 (by omega)).trans h2.1, (cell 8 (by omega)).trans h2.2.1, (cell 16 (by omega)).trans h2.2.2.1, (cell 24 (by omega)).trans h2.2.2.2⟩
theorem fine_quiet {t1 : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {code c input n : Nat} {q : Sandbox.Rights} : Deal.Fine j t1.mem code c input n q ↔ Deal.Fine j t.mem code c input n q := by
  unfold Deal.Fine; rw [word_quiet S r Q hj]
theorem quiet_trans {t1 v : Sys.State} (Q : Sys.Quiet t t1) (Q' : Sys.Quiet t1 v) : Sys.Quiet t v := ⟨fun i h => (Q'.mem i h).trans (Q.mem i h), Q'.disk.trans Q.disk⟩
theorem older_quiet {t1 v : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j < 3) (h : Deal.Older j t1 v) : Deal.Older j t v := fun i n w => (h i n w).trans (Q.mem i (by unfold Sys.Fixed; unfold Sys.PRC Sys.TAB Sys.MEM at w; omega))
/-- what the machine has done wrong since a later step, it has done since an earlier one -/
theorem gone_from {D m m' e : Nat} (h : m ≤ m') (g : Gone p D m' e) : Gone p D m e := by obtain ⟨i, a, w⟩ := g; exact ⟨i, by omega, w⟩
theorem failed_from {m m' e : Nat} (h : m ≤ m') (g : Failed p m' e) : Failed p m e := by obtain ⟨i, a, w⟩ := g; exact ⟨i, by omega, w⟩
theorem found_from {m m' e k : Nat} (h : m ≤ m') (g : Reported p m' e k) : Reported p m e k := by obtain ⟨⟨i, a, w⟩, q⟩ := g; exact ⟨⟨i, by omega, w⟩, q⟩
theorem right_from {f f' : Prop} {g g' : Nat → Prop} {w : Prop} (h : f → f') (h' : ∀ (k : Nat), g k → g' k) {D j : Nat} {t v : Sys.State} (r : Deal.Right f g w D j t v) : Deal.Right f' g' w D j t v := by
  obtain ⟨h1, h2, h3, h4, h5, h7, h6⟩ := r
  refine ⟨fun a b c => ?_, fun a b c => ?_, h3, h4, h5, fun a => ?_, h6⟩
  · obtain ⟨q, w⟩ := h1 a b c; exact ⟨q, w.imp id fun w => ⟨h w.1, w.2⟩⟩
  · obtain ⟨q, w⟩ := h2 a b c; exact ⟨q, w.imp id fun w => ⟨h w.1, w.2⟩⟩
  · obtain ⟨q, w1, w2⟩ := h7 a; exact ⟨q, fun M => (w1 M).imp (fun ⟨k, n, l, x⟩ => ⟨k, n, l.imp id (h' k), x⟩) id, w2⟩
/-! ## When the time begins -/
/-- `Later`, and what is noted of the time and of the keys where a process goes on -/
def Noted (src : Nat → List UInt8) (comp : Nat → CompiledA) (p : Nat → Real) (D : Nat) (b : Sys.State) (e : Nat) (t : Sys.State) (m0 c : Nat) : Prop :=
  (Later src comp p D b e) ∧ (∀ (i : Nat) (v : Sys.State), Enters i v (p e) → (Deal.since v.mem = c) ∧ (Deal.unit v.mem = Deal.unit t.mem) ∧ (KeysStay (Reported p m0 e) t v))
/-- the rounds of a command up to where a process goes on or the prompt comes back -/
def four (n : Nat) : Prop := n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12
theorem four_run {n : Nat} (h : four n) : Sys.running n := by unfold four at h; unfold Sys.running; omega
theorem Believed.counts (A : Believed P phys src comp N s) (S : Sys.Start b) (T : Stands b t (p m)) (f : four (phase t)) {j : Nat} (ej : n8 t.mem (CEL + 112) = j) : Deal.Says15 t (Deal.onward t j) (Deal.counted t j) := by
  refine Deal.counts S T.same.2.2 ej f fun f8 => ?_
  obtain ⟨c, H, _⟩ := id T; obtain ⟨h1, _, h3, h4, h5⟩ := A.came H f8; rw [ej] at h1 h3 h4 h5; exact ⟨h1, h3, h4, h5⟩
theorem struck_to {m0 m e e' k : Nat} (h : m0 ≤ m) (l : e ≤ e') (g : Struck p m e k) : Struck p m0 e' k := by obtain ⟨i, a, b, w⟩ := g; exact ⟨i, by omega, by omega, w⟩
/-- `Stays`, with the keys that the firmware has reported -/
theorem stays_found {m0 e : Nat} {v : Sys.State} (h : Deal.Stays t v.mem) (le : m ≤ e) (hd : Heard p m0 m t) : KeysStay (Reported p m0 e) t v :=
  fun k n l => (h.2 k n l).imp id fun ⟨f, q, n3⟩ => ⟨by rw [← q]; exact struck_to (Nat.le_refl _) le (hd f), n3⟩
theorem Believed.went_on (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : four (phase t)) {m0 : Nat} (hd : Heard p m0 m t) {j : Nat} (ej : n8 t.mem (CEL + 112) = j) {i : Nat} (hi : i < 4) {post : Prop → Sys.State → Prop} (g : GoesOn t i post) :
    ∃ (e : Nat), (m < e) ∧ ((∃ (v : Sys.State), (Enters i v (p e)) ∧ (post (Failed p m e) v) ∧ (Noted src comp p (n8 t.mem (CEL + 72)) b e t m0 (Deal.onward t j))) ∨ ((Bytes.Stopped (p e)) ∧ (Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)))) := by
  obtain ⟨e, l, ⟨v, E1, ⟨h, q1, q2, q3⟩, W⟩ | h⟩ := A.goes_on R S T (four_run f) hi ((A.counts S T f ej).goes hi (A.one_lap R S T (four_run f)).1 g)
  · refine ⟨e, l, .inl ⟨v, E1, h, W, fun i' v' E2 => ?_⟩⟩
    have em := E2.2.2.1.trans E1.2.2.1.symm
    exact ⟨by rw [em]; exact q1, by rw [em]; exact q2, stays_found (by rw [em]; exact q3) (by omega) hd⟩
  · exact ⟨e, l, .inr h⟩
/-- a round in which no process goes on, between: what stays, and what is noted then -/
theorem Believed.noted_on (A : Believed P phys src comp N s) (S : Sys.Start b) (T : Stands b t (p m)) (f : four (phase t)) {m0 : Nat} (hd : Heard p m0 m t) {j : Nat} (ej : n8 t.mem (CEL + 112) = j) (g : NoRing t) {t2 : Sys.State} (r : Sys.Round t t2) {e c : Nat} (le : m ≤ e)
    (W : Noted src comp p (n8 t2.mem (CEL + 72)) b e t2 m0 c) : Noted src comp p (n8 t.mem (CEL + 72)) b e t m0 c := by
  obtain ⟨q1, q2, q3⟩ := (A.counts S T f ej).next g r
  have q3 := stays_found (e := e) q3 le hd
  rw [nine S T.same.2.2 (four_run f) r] at W
  refine ⟨W.1, fun i v E1 => ?_⟩
  obtain ⟨w1, w2, w4⟩ := W.2 i v E1
  exact ⟨w1, w2.trans q2, fun k n l => (w4 k n l).elim (q3 k n) .inr⟩
theorem Believed.since_on (A : Believed P phys src comp N s) (S : Sys.Start b) (T : Stands b t (p m)) (f : four (phase t)) {j : Nat} (ej : n8 t.mem (CEL + 112) = j) (g : NoRing t) {t2 : Sys.State} (r : Sys.Round t t2) : Deal.since t2.mem = Deal.counted t j := ((A.counts S T f ej).next g r).1
/-- where nobody asks for a key -/
theorem onward_same {j : Nat} (n : Sys.kept t.mem j 0 ≠ 6) : Deal.onward t j = Deal.counted t j := if_neg fun h => n h.2.1
theorem onward_ten {j : Nat} (n : phase t ≠ 12) : Deal.onward t j = Deal.counted t j := if_neg fun h => n h.1
theorem counted_same {j : Nat} (n : phase t ≠ 8) : Deal.counted t j = Deal.since t.mem := if_neg fun h => n h.1
/-! ## The cases -/
/-- how a command can come back to the prompt -/
def Back (src : Nat → List UInt8) (comp : Nat → CompiledA) (b t : Sys.State) (gone : Prop) (r : Real) : Prop := ((Ended b r) ∧ (r.disks = t.disk)) ∨ ((Bytes.Stopped r) ∧ (gone ∨ Full src comp r))
theorem running_of {n : Nat} (h : n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 19) : Sys.running n := h
/-- the command is over: two rounds later the prompt is back -/
theorem Believed.over (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t))
    (g : (NoRing t) ∧ (∀ (t' : Sys.State), Sys.Round t t' → (phase t' = 19) ∧ (t'.disk = t.disk))) : ∃ (e : Nat), (m < e) ∧ (Back src comp b t (Gone p (n8 t.mem (CEL + 72)) m e) (p e)) := by
  obtain ⟨g1, g2⟩ := g
  have strict : ∀ {e : Nat}, m ≤ e → (Ended b (p e) ∨ Bytes.Stopped (p e)) → m < e := fun {e} h q => by
    rcases Nat.lt_or_eq_of_le h with l | l
    · exact l
    · subst l; rcases q with ⟨c, I, t2, H, w⟩ | q
      · have same := (Stands.same ⟨c, H, I⟩).1.trans T.same.1.symm
        have : phase t = 3 := by rw [← w.1]; unfold Sys.phase; rw [same]
        unfold Sys.running at f; omega
      · obtain ⟨c, _, I⟩ := T; exact (not_both q I).elim
  obtain ⟨e1, l1, ⟨t1, r1, T1, _⟩ | ⟨h1, h2⟩⟩ := A.next_round R S T f g1
  · obtain ⟨p1, d1⟩ := g2 _ r1
    obtain ⟨n1, w1⟩ := Deal.rounds.prompt b t1 S T1.same.2.2 p1
    obtain ⟨e2, l2, ⟨t2, r2, T2, _⟩ | ⟨h1, h2⟩⟩ := A.next_round R S T1 (by rw [p1]; exact running_of (by omega)) n1
    · obtain ⟨p2, d2⟩ := w1 _ r2; obtain ⟨c, H, I⟩ := id T2
      have E : Ended b (p e2) := ⟨c, I, t2, H, p2⟩
      exact ⟨e2, strict (by omega) (.inl E), .inl ⟨E, T2.same.2.1.symm.trans (d2.trans d1)⟩⟩
    · rw [nine S T.same.2.2 f r1] at h2; exact ⟨e2, strict (by omega) (.inr h1), .inr ⟨h1, h2.imp (gone_from l1) id⟩⟩
  · exact ⟨e1, strict l1 (.inr h1), .inr ⟨h1, h2⟩⟩
/-- a request of process `j`, seen by `sys` in the state `t1`; before that, `sys` may have looked for a key -/
theorem Believed.answer (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (r0 : Sys.Rounds b t) {t1 : Sys.State} {m0 j : Nat} (hm : m0 ≤ m) (T : Stands b t1 (p m)) (hj : j ≤ 3) (Q : Sys.Quiet t t1) (K : Deal.Same28 t t1) (hd : Heard p m0 m t1)
    (as : Deal.Asks b t1 j) (k18 : Sys.kept t.mem j 18 = 128) (f : four (phase t1)) :
    ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t1.mem (CEL + 72)) b e t1 m0 (Deal.counted t1 j)) := by
  have low := (A.one_lap R S T (four_run f)).2.1
  have mod : n8 t1.mem (CEL + 72) % 4294967296 = n8 t1.mem (CEL + 72) := Nat.mod_eq_of_lt (by omega)
  have k0 := kept_quiet Q hj (k := 0) (by decide); have k7 := kept_quiet Q hj (k := 7) (by decide); have k18' := kept_quiet Q hj (k := 18) (by decide)
  have E := A.endless R
  have n6 : Sys.kept t1.mem j 0 ≠ 6 := by rcases as.now with h | h; exact fun q => h.2.2 (.inl q); exact h.2.2
  have on := onward_same (t := t1) n6
  have bad : ∀ {e : Nat} {D : Nat}, D = n8 t1.mem (CEL + 72) → m < e → Bytes.Stopped (p e) ∧ (Gone p D m e ∨ Full src comp (p e)) → ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t1.mem (CEL + 72)) b e t1 m0 (Deal.counted t1 j)) := fun {e D} eD l h => by
    subst eD; exact ⟨e, l, h.2.elim (fun g => .gone (gone_from hm g) h.1) fun g => .full g h.1, ⟨fun _ _ q => absurd h.1 (q.not_stopped (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_stopped (by rw [E.code]; exact A.away))⟩⟩
  -- an answer
  have says : ∀ {post : Prop → Sys.State → Prop}, Sys.kept t1.mem j 0 ≠ 0 → Sys.kept t1.mem j 0 ≠ 4 → GoesOn t1 j post → (∀ (bd : Prop) (v : Sys.State), post bd v → ∀ (g : Nat → Prop) (w : Prop), Deal.Right bd g w (n8 t1.mem (CEL + 72)) j t1 v) →
      ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t1.mem (CEL + 72)) b e t1 m0 (Deal.counted t1 j)) := fun n0 n4 g w => by
    obtain ⟨e, l, ⟨v, E1, h, W⟩ | h⟩ := A.went_on R S T f hd as.who (by omega) g
    · exact ⟨e, l, .answered v k18 (by rw [← k0]; exact n0) (by rw [← k0]; exact n4) E1 (right_from (failed_from hm) (fun _ h => h) (right_quiet S r0 Q hj K (w _ _ h _ _))) (fun q => absurd (k0.trans q) n6), by rw [on] at W; exact W⟩
    · exact bad rfl l h
  by_cases c0 : Sys.kept t1.mem j 0 = 0
  · by_cases z : j = 0
    · obtain ⟨e, l, h | h⟩ := A.over R S T (four_run f) (Deal.rounds.over b t1 j S T.same.2.2 as.who (.inl ⟨z, .inl ⟨as, c0⟩⟩))
      · exact ⟨e, l, .finished z (.inl ⟨k18, by rw [← k0]; exact c0⟩) h.1 (h.2.trans Q.disk), ⟨fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away))⟩⟩
      · exact bad rfl l h
    · obtain ⟨e, l, ⟨v, E1, ⟨h1, h2, h3, h4⟩, W⟩ | h⟩ := A.went_on R S T f hd as.who (by omega) (Deal.rounds.ended b t1 j S T.same.2.2 as.who (by omega) as.ring (.inl ⟨as, c0⟩))
      · refine ⟨e, l, .ended v (by omega) (.inl ⟨k18, by rw [← k0]; exact c0⟩) E1 (h1.trans Q.disk) h2 (by rw [h3, k18', k7]) fun i a x y => (h4 i a x y).trans (Q.mem i ?_), by rw [on] at W; exact W⟩
        unfold Sys.Fixed; unfold Sys.PRC Sys.MEM at a; omega
      · exact bad rfl l h
  by_cases c4 : Sys.kept t1.mem j 0 = 4
  · by_cases w : ∃ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j t1.mem code c input n q ∧ Deal.Fine j t1.mem code c input n q
    · obtain ⟨code, c, input, n, q, w1, w2⟩ := w
      obtain ⟨g1, g2⟩ := Deal.rounds.start b t1 j code c input n q as c4 w1 w2
      obtain ⟨e1, l1, ⟨t2, r2, T2, _⟩ | h⟩ := A.next_round R S T (four_run f) g1
      · obtain ⟨p2, g3⟩ := g2 _ r2
        have j3 : j < 3 := w2.1
        obtain ⟨e, l, ⟨v, E1, ⟨h1, h2, h3⟩, W⟩ | h⟩ := A.went_on R S T2 (by rw [p2]; unfold four; omega) (fun h => by rw [p2] at h; omega) rfl (by omega) g3
        · rw [slice_quiet Q hj w2.2.1, slice_quiet Q hj w2.2.2.1] at h2
          exact ⟨e, by omega, .started v code c input n q k18 (by rw [← k0]; exact c4) ((asked_quiet Q hj).1 w1) ((fine_quiet S r0 Q hj).1 w2) E1 (h1.trans Q.disk) h2 (older_quiet Q j3 h3), A.noted_on S T f hd as.who g1 r2 (by omega) (by rw [onward_ten (by rw [p2]; decide), counted_same (by rw [p2]; decide), A.since_on S T f as.who g1 r2] at W; exact W)⟩
        · rw [nine S T.same.2.2 (four_run f) r2] at h; exact bad rfl (by omega) ⟨h.1, h.2.imp (gone_from l1) id⟩
      · refine bad rfl ?_ h
        rcases Nat.lt_or_eq_of_le l1 with l | l
        · exact l
        · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h.1 I).elim
    · have no : ∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j t1.mem code c input n q → ¬ Deal.Fine j t1.mem code c input n q := fun code c input n q a f => w ⟨code, c, input, n, q, a, f⟩
      have no' : ∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j t.mem code c input n q → ¬ Deal.Fine j t.mem code c input n q := fun code c input n q a f => no code c input n q ((asked_quiet Q hj).2 a) ((fine_quiet S r0 Q hj).2 f)
      have fin : ∀ {e : Nat} {v : Sys.State}, Enters j v (p e) → (v.disk = t1.disk) ∧ (∃ (x : Nat), (0 < x) ∧ (x < 4096) ∧ Deal.Says j t1 v (Deal.err x) (Deal.note j)) → Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e) := fun {e v} E1 ⟨h1, x, h2, h3, h4⟩ =>
        .not_started v x k18 (by rw [← k0]; exact c4) no' E1 (h1.trans Q.disk) h2 h3 (says_quiet Q h4)
      rcases Deal.rounds.not_start b t1 j as c4 no with g | ⟨g1, g2⟩
      · obtain ⟨e, l, ⟨v, E1, h, W⟩ | h⟩ := A.went_on R S T f hd as.who (by omega) g
        · exact ⟨e, l, fin E1 h, by rw [on] at W; exact W⟩
        · exact bad rfl l h
      · obtain ⟨e1, l1, ⟨t2, r2, T2, _⟩ | h⟩ := A.next_round R S T (four_run f) g1
        · obtain ⟨p2, g3⟩ := g2 _ r2
          obtain ⟨e, l, ⟨v, E1, h, W⟩ | h⟩ := A.went_on R S T2 (by rw [p2]; unfold four; omega) (fun h => by rw [p2] at h; omega) rfl (by omega) g3
          · exact ⟨e, by omega, fin E1 h, A.noted_on S T f hd as.who g1 r2 (by omega) (by rw [onward_ten (by rw [p2]; decide), counted_same (by rw [p2]; decide), A.since_on S T f as.who g1 r2] at W; exact W)⟩
          · rw [nine S T.same.2.2 (four_run f) r2] at h; exact bad rfl (by omega) ⟨h.1, h.2.imp (gone_from l1) id⟩
        · refine bad rfl ?_ h
          rcases Nat.lt_or_eq_of_le l1 with l | l
          · exact l
          · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h.1 I).elim
  by_cases c1 : Sys.kept t1.mem j 0 = 1
  · by_cases y : Sandbox.may (Sys.table t1.mem (ROW j)).read (Sys.kept t1.mem j 7)
    · by_cases i : Deal.Its true (Sys.kept t1.mem j 6) 512
      · refine says c0 c4 (Deal.rounds.read b t1 j as c1 y i) fun bd v h _ _ => ?_
        rw [mod] at h; exact ⟨fun _ _ _ => h, fun e => by omega, fun e => by rcases e with e | e; exact absurd y e.2; omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by rcases e with e | e | e | e; exact absurd i e.2; all_goals omega⟩
      · exact says c0 c4 (Deal.rounds.other b t1 j as (.inl ⟨c1, i⟩)) fun bd v h _ _ => ⟨fun _ _ q => absurd q i, fun e => by omega, fun e => by rcases e with e | e; exact absurd y e.2; omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => h⟩
    · refine says c0 c4 (Deal.rounds.refused b t1 j as (.inl ⟨c1, y⟩)) fun bd v h _ _ => ⟨fun _ q => absurd q y, fun e => by omega, fun _ => h, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, ?_⟩⟩
      have h := h.2; split at h
      · exact ⟨13, by decide, by decide, h⟩
      · exact ⟨14, by decide, by decide, h⟩
  by_cases c2 : Sys.kept t1.mem j 0 = 2
  · by_cases y : Sandbox.may (Sys.table t1.mem (ROW j)).write (Sys.kept t1.mem j 7)
    · by_cases i : Deal.Its false (Sys.kept t1.mem j 6) 512
      · refine says c0 c4 (Deal.rounds.write b t1 j as c2 y i) fun bd v h _ _ => ?_
        rw [mod] at h; exact ⟨fun e => by omega, fun _ _ _ => h, fun e => by rcases e with e | e; omega; exact absurd y e.2, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by rcases e with e | e | e | e; omega; exact absurd i e.2; all_goals omega⟩
      · exact says c0 c4 (Deal.rounds.other b t1 j as (.inr (.inl ⟨c2, i⟩))) fun bd v h _ _ => ⟨fun e => by omega, fun _ _ q => absurd q i, fun e => by rcases e with e | e; omega; exact absurd y e.2, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => h⟩
    · refine says c0 c4 (Deal.rounds.refused b t1 j as (.inr ⟨c2, y⟩)) fun bd v h _ _ => ⟨fun e => by omega, fun _ q => absurd q y, fun _ => h, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, ?_⟩⟩
      have h := h.2; split at h
      · exact ⟨13, by decide, by decide, h⟩
      · exact ⟨14, by decide, by decide, h⟩
  by_cases c3 : Sys.kept t1.mem j 0 = 3
  · by_cases i : Deal.Its false (Sys.kept t1.mem j 7) (Sys.kept t1.mem j 6) ∧ Sys.kept t1.mem j 6 ≤ 4096
    · exact says c0 c4 (Deal.rounds.print b t1 j as c3 i.1 i.2) fun bd v h _ _ => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun _ _ _ => h, fun e => by omega, fun e => by omega, fun e => by rcases e with e | e | e | e; omega; omega; exact absurd i e.2; omega⟩
    · exact says c0 c4 (Deal.rounds.other b t1 j as (.inr (.inr (.inl ⟨c3, i⟩)))) fun bd v h _ _ => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun _ q w => absurd ⟨q, w⟩ i, fun e => by omega, fun e => by omega, fun _ => h⟩
  by_cases c5 : Sys.kept t1.mem j 0 = 5
  · exact says c0 c4 (Deal.rounds.flush b t1 j as c5) fun bd v h _ _ => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => h, fun e => by omega, fun e => by omega⟩
  · exact says c0 c4 (Deal.rounds.other b t1 j as (.inr (.inr (.inr (by omega))))) fun bd v h _ _ => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => h⟩
/-- **one that asks for a key**, seen by `sys` in the state `t1`, in which it has just looked; `n`: how often it has waited since the request, which was seen in `t`. A key, or Ctrl+C, or the time has passed, or it waits once more; after at most 201 rounds the time has passed -/
theorem Believed.waited (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (r0 : Sys.Rounds b t) {m0 j D : Nat} (hj : j ≤ 3) (k18 : Sys.kept t.mem j 18 = 128) (k0 : Sys.kept t.mem j 0 = 6) : ∀ (fuel : Nat) {t1 : Sys.State} {m n : Nat}, (201 ≤ n + fuel) → (n ≤ 200) → (m0 ≤ m) →
    Stands b t1 (p m) → (Sys.Quiet t t1) → (Deal.Same28 t t1) → (Deal.unit t1.mem = Deal.unit t.mem) → (phase t1 = 12) → (n8 t1.mem (CEL + 112) = j) → (n8 t1.mem (CEL + 72) = D) → (Heard p m0 m t1) → (n8 t1.mem (CEL + 320) = n) → (Paused p m0 m n) →
    ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p D m0 e) (Full src comp (p e)) b D j t (p e)) ∧ (Noted src comp p D b e t m0 (if Deal.MayWait t.mem j then 0 else Deal.since t1.mem)) := by
  intro fuel; induction fuel with
  | zero => intro t1 m n h1 h2; omega
  | succ fuel ih =>
    intro t1 m n hf hn hm T1 Q K un p1 e1j eD hd c40 pa
    subst eD
    have E := A.endless R
    have g4 : four (phase t1) := .inr (.inr (.inr p1))
    have k0' := kept_quiet Q hj (k := 0) (by decide); have k7 := kept_quiet Q hj (k := 7) (by decide)
    have mw := may_same S r0 Q hj
    have bad : ∀ {e : Nat}, m < e → Bytes.Stopped (p e) ∧ (Gone p (n8 t1.mem (CEL + 72)) m e ∨ Full src comp (p e)) → ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t1.mem (CEL + 72)) b e t m0 (if Deal.MayWait t.mem j then 0 else Deal.since t1.mem)) := fun {e} l h =>
      ⟨e, l, h.2.elim (fun g => .gone (gone_from hm g) h.1) fun g => .full g h.1, ⟨fun _ _ q => absurd h.1 (q.not_stopped (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_stopped (by rw [E.code]; exact A.away))⟩⟩
    by_cases c3 : n8 t1.mem (CEL + 16) / 65536 = 3
    · obtain ⟨e, l, h | h⟩ := A.over R S T1 (four_run g4) (Deal.rounds.over b t1 j S T1.same.2.2 e1j (.inr (.inr ⟨.inr p1, c3⟩)))
      · exact ⟨e, l, .key t1 (by omega) T1.same.2.2 (.inr p1) c3 Q.disk h.1 (h.2.trans Q.disk), ⟨fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away))⟩⟩
      · exact bad l h
    obtain ⟨w1, w2⟩ := Deal.rounds.wait b t1 j S T1.same.2.2 p1 e1j (k0'.trans k0) c3 (by omega)
    have on : Deal.onward t1 j = if Deal.MayWait t.mem j then 0 else Deal.since t1.mem := by
      unfold Deal.onward; rw [counted_same (by omega)]; by_cases M : Deal.MayWait t.mem j
      · rw [if_pos ⟨p1, k0'.trans k0, mw.2 M⟩, if_pos M]
      · rw [if_neg fun h => M (mw.1 h.2.2), if_neg M]
    -- what `t1` and `t` have in common
    have back : ∀ {e c : Nat}, Noted src comp p (n8 t1.mem (CEL + 72)) b e t1 m0 c → Noted src comp p (n8 t1.mem (CEL + 72)) b e t m0 c := fun {e c} W => ⟨W.1, fun i v E1 => by
      obtain ⟨a1, a2, a4⟩ := W.2 i v E1
      exact ⟨a1, a2.trans un, fun k n l => (a4 k n l).imp (lay_same K k).1 id⟩⟩
    have fin : ∀ {post : Prop → Sys.State → Prop}, GoesOn t1 j post → (∀ (e : Nat), m < e → ∀ (bd : Prop) (v : Sys.State), post bd v → Deal.Right bd (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (n8 t1.mem (CEL + 72)) j t1 v) →
        ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Reported p m0 e) (Silent p b m0 e (Sys.kept t.mem j 7)) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t1.mem (CEL + 72)) b e t m0 (if Deal.MayWait t.mem j then 0 else Deal.since t1.mem)) := fun g w => by
      obtain ⟨e, l, ⟨v, E1, h, W⟩ | h⟩ := A.went_on R S T1 g4 hd e1j (by omega) g
      · rw [on] at W; exact ⟨e, l, .answered v k18 (by omega) (by omega) E1 (right_from (failed_from hm) (fun _ h => h) (right_quiet S r0 Q hj K (w e l _ _ h))) (fun _ _ => ⟨_, struck_to (Nat.le_refl _) (by omega) (hd (.inr p1)), c3⟩), back W⟩
      · exact bad l h
    have k0 := k0'.trans k0
    by_cases M : Deal.MayWait t1.mem j
    · rcases w2 M with ⟨k, n0, g⟩ | ⟨z, ms, g⟩ | ⟨ms, g1, lk, g2⟩
      · refine fin g fun e l bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, fun _ => .inl ⟨k, n0, h.2.1.imp id fun q => ?_, h.2.2⟩, fun no => absurd M no⟩, fun e => by omega⟩
        subst q; exact ⟨struck_to (Nat.le_refl _) (by omega) (hd (.inr p1)), c3⟩
      · refine fin g fun e l bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, fun _ => .inr ⟨⟨m, n, t1, l, pa, by rw [← k7, ← c40]; exact ms, T1, p1, z, ?_⟩, h.2⟩, fun no => absurd M no⟩, fun e => by omega⟩
        have q := hd (.inr p1); rw [z] at q; exact q
      · obtain ⟨e1, l1, ⟨t2, r2, T2, _, hd2, rs⟩ | h⟩ := A.next_round R S T1 (four_run g4) g1
        · obtain ⟨p2, Q2, K2, c2⟩ := g2 _ r2
          have rs := rs lk
          have l : m < e1 := by obtain ⟨i, a, b, _⟩ := rs; omega
          have m7 := M.2
          obtain ⟨q1, q2, _⟩ := (A.counts S T1 g4 e1j).next g1 r2
          obtain ⟨e, l2, h1, h2⟩ := ih (t1 := t2) (m := e1) (n := n + 1) (by omega) (by omega) (by omega) T2 (quiet_trans Q Q2) (fun i a b => (K2 i a b).trans (K i a b)) (q2.trans un) p2
            ((Sys.n8_same fun i a b => Q2.mem i (.inr (.inl ⟨a, b⟩))).trans e1j) (nine S T1.same.2.2 (four_run g4) r2) (fun h => struck_to hm (Nat.le_refl _) (hd2 h)) (by rw [c2, c40]) (.more m e1 n pa rs)
          rw [q1, counted_same (by omega)] at h2
          exact ⟨e, by omega, h1, h2⟩
        · refine bad ?_ h
          rcases Nat.lt_or_eq_of_le l1 with l | l
          · exact l
          · subst l; obtain ⟨c, _, I⟩ := T1; exact (not_both h.1 I).elim
    · exact fin (w1 M) fun e l bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, fun q => absurd q M, fun _ => h.2⟩, fun e => by omega⟩
/-- **`serves`**, from the rounds of `sys` -/
theorem Believed.serves (A : Believed P phys src comp N s) (full : Full512 d) (R : ∀ (n : Nat), Run N s d n p) (m j : Nat) (b t : Sys.State) (S : Sys.Start b) (T : Stands b t (p m)) (f8 : phase t = 8) (ej : n8 t.mem (CEL + 112) = j) :
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Served (Failed p m e) (Reported p m e) (Silent p b m e (Sys.kept t.mem j 7)) (Gone p d' m e) (Full src comp (p e)) b d' j t (p e)) ∧ (Later src comp p d' b e) ∧ (∀ (i : Nat) (v : Sys.State), Enters i v (p e) → (Counted j t v) ∧ (KeysStay (Reported p m e) t v))) := by
  have f : Sys.running (phase t) := .inl f8
  have E := A.endless R
  have r0 := T.same.2.2
  have low := (A.one_lap R S T f).2.1
  have hj : j ≤ 3 := by rw [← ej]; exact (cells_at S r0).2.1
  rw [Nat.mod_eq_of_lt (show n8 t.mem (CEL + 72) < 4294967296 by omega)]; dsimp only
  suffices z : ∃ (e : Nat), (m < e) ∧ (Served (Failed p m e) (Reported p m e) (Silent p b m e (Sys.kept t.mem j 7)) (Gone p (n8 t.mem (CEL + 72)) m e) (Full src comp (p e)) b (n8 t.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t.mem (CEL + 72)) b e t m (if Sys.kept t.mem j 18 = 128 ∧ Sys.kept t.mem j 0 = 6 ∧ Deal.MayWait t.mem j then 0 else Deal.counted t j)) by
    obtain ⟨e, l, h, W, q⟩ := z
    have c : Deal.counted t j = if 32 ≤ Sys.kept t.mem j 18 ∧ n8 t.mem (CEL + 120) = 0 then Sys.kept t.mem j 22 else n8 t.mem (CEL + 120) := by unfold Deal.counted Deal.since; simp only [f8, true_and]
    rw [c] at q; exact ⟨e, l, h, W, fun i v E1 => ⟨⟨(q i v E1).1, (q i v E1).2.1⟩, (q i v E1).2.2⟩⟩
  have f4 : four (phase t) := .inl f8
  have hd : Heard p m m t := fun h => by omega
  have on := onward_ten (t := t) (j := j) (by omega)
  obtain ⟨k21, k18, n2, n8', n18⟩ : (Sys.kept t.mem j 21 % 4 = 3) ∧ (Sys.kept t.mem j 18 < 256) ∧ (Sys.kept t.mem j 18 ≠ 2) ∧ (Sys.kept t.mem j 18 ≠ 8) ∧ (Sys.kept t.mem j 18 ≠ 18) := by obtain ⟨c, H, _⟩ := id T; have := A.came H f8; rw [ej] at this; exact this
  have bad : ∀ {e m1 D : Nat}, D = n8 t.mem (CEL + 72) → m ≤ m1 → m < e → Bytes.Stopped (p e) ∧ (Gone p D m1 e ∨ Full src comp (p e)) → ∃ (e : Nat), (m < e) ∧ (Served (Failed p m e) (Reported p m e) (Silent p b m e (Sys.kept t.mem j 7)) (Gone p (n8 t.mem (CEL + 72)) m e) (Full src comp (p e)) b (n8 t.mem (CEL + 72)) j t (p e)) ∧ (Noted src comp p (n8 t.mem (CEL + 72)) b e t m (if Sys.kept t.mem j 18 = 128 ∧ Sys.kept t.mem j 0 = 6 ∧ Deal.MayWait t.mem j then 0 else Deal.counted t j)) := fun {e m1 D} eD l1 l h => by
    subst eD; exact ⟨e, l, h.2.elim (fun g => .gone (gone_from l1 g) h.1) fun g => .full g h.1, ⟨fun _ _ q => absurd h.1 (q.not_stopped (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_stopped (by rw [E.code]; exact A.away))⟩⟩
  have len : ∀ {t1 : Sys.State} {m1 : Nat}, Stands b t1 (p m1) → ∀ (e : Nat), (t1.disk (n8 t1.mem (CEL + 72) % 4294967296) e).length = 512 := fun {t1 m1} T1 e => by rw [T1.same.2.1]; exact A.blocks R full m1 _ e
  by_cases c15 : Sys.kept t.mem j 18 = 15
  · obtain ⟨e, l, ⟨v, E1, h, W⟩ | h⟩ := A.went_on R S T f4 hd ej (by omega) (Deal.rounds.on b t j S r0 ej (.inl ⟨f8, k21, c15⟩))
    · exact ⟨e, l, .on v (by omega) (.inr c15) E1 h, by rw [if_neg fun q => by omega]; rw [on] at W; exact W⟩
    · exact bad rfl (Nat.le_refl m) l h
  by_cases c32 : Sys.kept t.mem j 18 < 32
  · have fa : Fault (Sys.kept t.mem j 18) := ⟨c32, c15, n2, n8', n18⟩
    by_cases z : j = 0
    · obtain ⟨e, l, h | h⟩ := A.over R S T f (Deal.rounds.over b t j S r0 ej (.inl ⟨z, .inr ⟨f8, k21, fa⟩⟩))
      · exact ⟨e, l, .finished z (.inr fa) h.1 h.2, ⟨fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away))⟩⟩
      · exact bad rfl (Nat.le_refl m) l h
    · obtain ⟨e, l, ⟨v, E1, ⟨h1, h2, h3, h4⟩, W⟩ | h⟩ := A.went_on R S T f4 hd ej (by omega) (Deal.rounds.ended b t j S r0 ej (by omega) k21 (.inr ⟨f8, fa⟩))
      · exact ⟨e, l, .ended v (by omega) (.inr fa) E1 h1 h2 h3 h4, by rw [if_neg fun q => by omega]; rw [on] at W; exact W⟩
      · exact bad rfl (Nat.le_refl m) l h
  by_cases late : Late t.mem j
  · obtain ⟨e, l, h | h⟩ := A.over R S T f (Deal.rounds.over b t j S r0 ej (.inr (.inl ⟨f8, k21, by omega, late⟩)))
    · exact ⟨e, l, .late (by omega) late h.1 h.2, ⟨fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away))⟩⟩
    · exact bad rfl (Nat.le_refl m) l h
  by_cases now : Sys.kept t.mem j 18 = 128 ∧ ¬ Due t.mem j
  · obtain ⟨e, l, h⟩ := A.answer R S r0 (Nat.le_refl m) T hj ⟨fun _ _ => rfl, rfl⟩ (fun _ _ _ => rfl) hd ⟨S, r0, ej, now.1, k21, len T, .inl ⟨f8, late, now.2⟩⟩ now.1 f4
    exact ⟨e, l, h.1, by rw [if_neg fun q => now.2 (.inl q.2.1)]; exact h.2⟩
  -- `sys` looks for a key first
  obtain ⟨g1, _, g2⟩ := Deal.rounds.look b t j S r0 f8 ej k21 (by omega) late fun h => Classical.not_not.1 fun x => now ⟨h, x⟩
  obtain ⟨e1, l1, ⟨t1, r1, T1, _, hd1, _⟩ | h⟩ := A.next_round R S T f g1
  · obtain ⟨p1, Q, K, c40⟩ := g2 _ r1
    have D1 := nine S r0 f r1
    have g4 : four (phase t1) := by rw [p1]; unfold four; split <;> omega
    have n8' : phase t1 ≠ 8 := by rw [p1]; split <;> omega
    have f1 : Sys.running (phase t1) := by rw [p1]; split <;> exact running_of (by omega)
    have ph : phase t1 = 11 ∨ phase t1 = 12 := by rw [p1]; split <;> omega
    have e1j : n8 t1.mem (CEL + 112) = j := (Sys.n8_same fun i a b => Q.mem i (.inr (.inl ⟨a, b⟩))).trans ej
    by_cases c3 : n8 t1.mem (CEL + 16) / 65536 = 3
    · obtain ⟨e, l, h | h⟩ := A.over R S T1 f1 (Deal.rounds.over b t1 j S T1.same.2.2 e1j (.inr (.inr ⟨ph, c3⟩)))
      · exact ⟨e, by omega, .key t1 (by omega) T1.same.2.2 ph c3 Q.disk h.1 (h.2.trans Q.disk), ⟨fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away)), fun _ _ q => absurd h.1 (q.not_ended (by rw [E.code]; exact A.away))⟩⟩
      · rw [D1] at h; exact bad rfl l1 (by omega) h
    have k0 := kept_quiet Q hj (k := 0) (by decide)
    have q1 := A.since_on S T f4 ej g1 r1
    have q2 := ((A.counts S T f4 ej).next g1 r1).2.1
    by_cases c128 : Sys.kept t.mem j 18 = 128
    · rw [if_pos c128] at p1
      by_cases k6 : Sys.kept t.mem j 0 = 6
      · obtain ⟨e, l, h1, h2⟩ := A.waited R S r0 hj c128 k6 201 (n := 0) (by omega) (by omega) l1 T1 Q K q2 p1 e1j D1 hd1 (c40 c128) (.none e1 l1)
        rw [q1] at h2; simp only [c128, k6, true_and]; exact ⟨e, by omega, h1, h2⟩
      · obtain ⟨e, l, h⟩ := A.answer R S r0 l1 T1 hj Q K hd1 ⟨S, T1.same.2.2, e1j, (kept_quiet Q hj (by decide)).trans c128, by rw [kept_quiet Q hj (by decide)]; exact k21, len T1, .inr ⟨p1, c3, by rw [k0]; exact k6⟩⟩ c128 g4
        have W := h.2; rw [counted_same n8', q1] at W
        have W := A.noted_on S T f4 hd ej g1 r1 (by omega) W; have h := h.1; rw [D1] at h; exact ⟨e, by omega, h, by rw [if_neg fun q => k6 q.2.1]; exact W⟩
    · rw [if_neg c128] at p1
      obtain ⟨e, l, ⟨v, E1, h, W⟩ | h⟩ := A.went_on R S T1 g4 hd1 e1j (by omega) (Deal.rounds.on b t1 j S T1.same.2.2 e1j (.inr ⟨p1, c3⟩))
      · rw [onward_ten (by omega), counted_same n8', q1] at W
        exact ⟨e, by omega, .on v c128 (.inl (by omega)) E1 (quiet_trans Q h), A.noted_on S T f4 hd ej g1 r1 (by omega) (by rw [if_neg fun q => c128 q.1]; exact W)⟩
      · rw [D1] at h; exact bad rfl l1 (by omega) h
  · refine bad rfl (Nat.le_refl m) ?_ h
    rcases Nat.lt_or_eq_of_le l1 with l | l
    · exact l
    · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h.1 I).elim
/-- **all six promises, from two of them**: `sd` is the line `stands`, proved in Stood.lean, and `st` the line `starts`, proved in Begins.lean -/
theorem promises_from (A : Believed P phys src comp N s) (sd : ∀ (d : Disks) (p : Nat → Real), Unending N s d p → (Opens src comp d p) ∧ (∀ (m : Nat) (b t : Sys.State), Sys.Start b → Stands b t (p m) → (OneUnit b t) ∧ (Follows src comp p m b t)))
    (st : ∀ (d : Disks) (p : Nat → Real), (∀ (i q : Nat), (d i q).length = 512) → Unending N s d p → ∀ (m : Nat) (b t : Sys.State) (k : Sandbox.Rights) (name : List UInt8) (ws : List (List UInt8)) (f : List UInt8), Typed p m b t k name ws → Deal.Given t k → Sandbox.program (Sys.blocks1 t) (Sys.part1 t) name = some f →
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; (Started (Failed p m e) (Gone p d' m e) (Full src comp (p e)) (Long (Sys.part1 t) name) b f k ws t (p e)) ∧ (Later src comp p d' b e))) : Promises src comp N s :=
  ⟨one_never A, sd, one_typed A, one_blind A, fun _ _ full R m j b t S T f e => A.serves full R m j b t S T f e, st⟩
/-! ## Two systems that the statement refuses
They keep `never`, `typed` and `blind`, and answer the first request well. -/
/-- what one that has asked for a key gets, if it is the one that goes on -/
theorem asked_gets {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t v : Sys.State} {r : Real} (A : Away r.cpu.code) (q : Sys.kept t.mem j 18 = 128) (k6 : Sys.kept t.mem j 0 = 6) (E : Enters j v r) (w : Served fails found silent gone full b d j t r) :
    ((v.disk = t.disk) ∧ (Deal.MayWait t.mem j → (∃ (k : Nat), (k ≠ 0) ∧ (Deal.Taken t.mem v.mem k ∨ found k) ∧ Deal.Hands j t v k) ∨ (silent ∧ Deal.Says j t v 0 Deal.noByte)) ∧
      (¬ Deal.MayWait t.mem j → Deal.Says j t v (if (Sys.rightsOf t.mem j).keys = true then Deal.err 22 else Deal.err 13) Deal.noByte)) ∧ (Deal.MayWait t.mem j → ∃ (k : Nat), found k) := by
  cases w with
  | answered v' _ _ _ E' h l =>
    have em := E'.2.2.1.trans E.2.2.1.symm; have ed := E'.2.2.2.trans E.2.2.2.symm
    obtain ⟨x1, x2, x3⟩ := h.wait k6; unfold Deal.Hands Deal.Says at x2; unfold Deal.Says at x3; unfold Deal.Hands Deal.Says; rw [em] at x2 x3; rw [ed] at x1; exact ⟨⟨x1, x2, x3⟩, l k6⟩
  | on _ n => exact absurd q n
  | started _ _ _ _ _ _ _ n => rw [k6] at n; cases n
  | not_started _ _ _ n => rw [k6] at n; cases n
  | ended _ _ n => rcases n with ⟨_, n⟩ | n; rw [k6] at n; cases n; unfold Fault at n; omega
  | finished _ _ e => exact absurd e (E.not_ended A)
  | late _ _ e => exact absurd e (E.not_ended A)
  | key _ _ _ _ _ _ e => exact absurd e (E.not_ended A)
  | gone _ n => exact absurd n (E.not_stopped A)
  | full _ n => exact absurd n (E.not_stopped A)
theorem Paused.le {m e n : Nat} (h : Paused p m e n) : m ≤ e := by
  induction h with
  | none _ h => exact h
  | more _ _ _ _ rs ih => obtain ⟨_, a, b, _⟩ := rs; omega
/-- **one that hangs after that**: a process goes on at step `e`, and from there on no round begins and the machine does not stop -/
theorem hangs_bad {d e : Nat} {b v : Sys.State} {i : Nat} (E : Enters i v (p e)) (loop : ∀ (e' : Nat), e < e' → ∀ (t : Sys.State), ¬ Stands b t (p e')) (on : ∀ (e' : Nat), e < e' → ¬ Bytes.Stopped (p e')) : ¬ Later src comp p d b e := fun L => by
  obtain ⟨e', l, ⟨t, T, _⟩ | ⟨h, _⟩⟩ := L i v E
  · exact loop e' l t T
  · exact on e' l h
/-- **one that stops with `too little memory`, and no program gave up**: whatever the machine ran last, nano's compiler gives it a result. The first request was one for a block that the process may read -/
theorem stops_bad {fails silent gone : Prop} {found : Nat → Prop} {d j : Nat} {b t : Sys.State} {r : Real} (q : Allowed j t) (A : Away r.cpu.code) (h : Bytes.Stopped r) (there : ¬ gone) (well : ∀ (k n : Nat), Order (memOf r.cpu) k n → semOf (src k) (comp k) (Base.slice (view (memOf r.cpu)) 0 n) ≠ none) :
    ¬ Served fails found silent gone (Full src comp r) b d j t r := by
  have no : ¬ Ended b r := fun ⟨_, I, _⟩ => not_both h I
  obtain ⟨q1, q2, _, _⟩ := q; intro w
  cases w with
  | answered _ _ _ _ e => exact e.not_stopped A h
  | on _ n => exact n q1
  | started _ _ _ _ _ _ _ n => rw [q2] at n; cases n
  | not_started _ _ _ n => rw [q2] at n; cases n
  | ended _ _ n => rcases n with ⟨_, n⟩ | n; rw [q2] at n; cases n; unfold Fault at n; omega
  | finished _ _ e => exact no e
  | late _ _ e => exact no e
  | key _ _ _ _ _ _ e => exact no e
  | gone n => exact there n
  | full n => obtain ⟨k, n, _, _, o, z⟩ := n; exact well k n o z
/-- **one that says "the time is over" to everybody at once**: at the first request nothing is noted yet, no key came, and the prompt is back -/
theorem at_once_bad {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t : Sys.State} {r : Real} (q : Allowed j t) (A : Away r.cpu.code) (z : Sys.Unmarked t.mem) (h : Ended b r) (none : ∀ (t' : Sys.State), Sys.Rounds b t' → n8 t'.mem (CEL + 16) / 65536 ≠ 3) : ¬ Served fails found silent gone full b d j t r := by
  have no : ¬ Bytes.Stopped r := fun q => by obtain ⟨_, I, _⟩ := h; exact not_both q I
  obtain ⟨q1, q2, _, _⟩ := q; intro w
  cases w with
  | answered _ _ _ _ e => exact e.not_ended A h
  | on _ n => exact n q1
  | started _ _ _ _ _ _ _ n => rw [q2] at n; cases n
  | not_started _ _ _ n => rw [q2] at n; cases n
  | ended _ _ n => rcases n with ⟨_, n⟩ | n; rw [q2] at n; cases n; unfold Fault at n; omega
  | finished _ n => rcases n with ⟨_, n⟩ | n; rw [q2] at n; cases n; unfold Fault at n; omega
  | late _ n => exact n.1 (by show UInt64.ofNat (n8 t.mem (CEL + 120)) = 0; rw [show n8 t.mem (CEL + 120) = 0 from z]; rfl)
  | key _ _ r1 _ n => exact none _ r1 n
  | gone _ n => exact no n
  | full _ n => exact no n
/-- **one that says it to everybody at the second request**: at the first it answers well, but notes 1 as the begin, and not the clock -/
theorem early_note_bad {j : Nat} {t v : Sys.State} (n6 : Sys.kept t.mem j 0 ≠ 6) (q : 32 ≤ Sys.kept t.mem j 18) (z : Sys.Unmarked t.mem) (c : Sys.kept t.mem j 22 ≠ 1) (w : n8 v.mem (CEL + 120) = 1) : ¬ Counted j t v := fun h => by
  have h := h.1; rw [if_neg fun q => n6 q.2.1, if_pos ⟨q, z⟩, w] at h; exact c h.symm
/-- **one that makes the unit of time 0** -/
theorem no_unit_bad {j : Nat} {t v : Sys.State} (c : n8 t.mem (CEL + 48) ≠ 0) (w : n8 v.mem (CEL + 48) = 0) : ¬ Counted j t v := fun h => c (h.2.symm.trans w)
/-- **what it gives**: if the time is over at the next request or interrupt (`t'`), then more than 200 units have gone since the first (`t`), if that was not a wait for a key -/
theorem since_first [F : Firm] {j j' : Nat} {t v t' : Sys.State} (n6 : Sys.kept t.mem j 0 ≠ 6) (q : 32 ≤ Sys.kept t.mem j 18) (z : Sys.Unmarked t.mem) (C : Counted j t v) (H : Home9 j' v.mem v.disk t') (L : Late t'.mem j') :
    200 * UInt64.ofNat (n8 t.mem (CEL + 48)) < UInt64.ofNat (Sys.kept t'.mem j' 22) - UInt64.ofNat (Sys.kept t.mem j 22) := by
  obtain ⟨_, _, _, _, M⟩ := H; obtain ⟨c1, c2⟩ := C; rw [if_neg fun q => n6 q.2.1, if_pos ⟨q, z⟩] at c1
  have e1 : n8 t'.mem (CEL + 120) = n8 v.mem (CEL + 120) := Sys.n8_same fun i a b => M i (by unfold Sys.Mark; omega)
  have e2 : n8 t'.mem (CEL + 48) = n8 v.mem (CEL + 48) := Sys.n8_same fun i a b => M i (by unfold Sys.Mark; omega)
  have l := L.2; dsimp only at l; rw [show CEL + 8 * 15 = CEL + 120 from rfl, show CEL + 8 * 6 = CEL + 48 from rfl, e1, e2, c1, c2] at l; exact l
/-! Waiting for a key. Process `j` has asked for one; then it goes on with `v` -/
/-- **one that hands over a key without `keys:`**, to the first process or to a child: `rightsOf` says what this process itself has, whatever its parent has or what was typed -/
theorem no_right_bad {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t v : Sys.State} {r : Real} (A : Away r.cpu.code) (q : Sys.kept t.mem j 18 = 128) (k6 : Sys.kept t.mem j 0 = 6) (E : Enters j v r) (one : Sys.kept v.mem j 0 = 1)
    (no : (Sys.rightsOf t.mem j).keys = false) : ¬ Served fails found silent gone full b d j t r := fun w => by
  have m : ¬ Deal.MayWait t.mem j := fun M => by have := M.1; rw [no] at this; cases this
  have x := (asked_gets A q k6 E w).1.2.2 m
  have e := x.1; rw [one] at e; split at e <;> exact absurd e (by decide)
/-- **one that makes up a key, or hands over Ctrl+C**: it was not kept, and the firmware has not reported it, or it is Ctrl+C -/
theorem made_up_bad {fails silent gone full : Prop} {p : Nat → Real} {m e : Nat} {d j k : Nat} {b t v : Sys.State} {r : Real} (A : Away r.cpu.code) (q : Sys.kept t.mem j 18 = 128) (k6 : Sys.kept t.mem j 0 = 6) (E : Enters j v r) (one : Sys.kept v.mem j 0 = 1) (key : Sys.kept v.mem j 2 = k)
    (new : ¬ Deal.Lay t.mem k) (no : ¬ Struck p m e k ∨ k / 65536 = 3) : ¬ Served fails (Reported p m e) silent gone full b d j t r := fun w => by
  by_cases M : Deal.MayWait t.mem j
  · rcases (asked_gets A q k6 E w).1.2.1 M with ⟨k', _, l, h⟩ | ⟨_, h⟩
    · rw [h.2.1] at key; subst key; exact l.elim (fun ⟨i, a, b, _⟩ => new ⟨i, a, b⟩) fun f => no.elim (fun n => n f.1) fun n => f.2 n
    · have e := h.1; rw [one] at e; cases e
  · have e := ((asked_gets A q k6 E w).1.2.2 M).1; rw [one] at e; split at e <;> exact absurd e (by decide)
/-- **one that keeps a key that nobody has pressed, or Ctrl+C**, to hand it over later -/
theorem keeps_bad {p : Nat → Real} {m e k : Nat} {t v : Sys.State} (n : k ≠ 0) (new : ¬ Deal.Lay t.mem k) (l : Deal.Lay v.mem k) (no : ¬ Struck p m e k ∨ k / 65536 = 3) : ¬ KeysStay (Reported p m e) t v := fun h =>
  (h k n l).elim new fun f => no.elim (fun n => n f.1) fun n => f.2 n
/-- **one that says "the time has passed" at once**, to a process that wants to wait -/
theorem hasty_bad {fails gone full : Prop} {found : Nat → Prop} {p : Nat → Real} {m e : Nat} {d j : Nat} {b t v : Sys.State} {r : Real} (A : Away r.cpu.code) (q : Sys.kept t.mem j 18 = 128) (k6 : Sys.kept t.mem j 0 = 6) (may : Deal.MayWait t.mem j) (w0 : Sys.kept t.mem j 7 ≠ 0) (E : Enters j v r) (zero : Sys.kept v.mem j 0 = 0)
    (none : ¬ Rested p m e) : ¬ Served fails found (Silent p b m e (Sys.kept t.mem j 7)) gone full b d j t r := fun w => by
  rcases (asked_gets A q k6 E w).1.2.1 may with ⟨_, _, _, h⟩ | ⟨⟨i, n, _, le, pa, ms, _⟩, _⟩
  · have e := h.1; rw [zero] at e; cases e
  · cases pa with
    | none => omega
    | more i' _ n pa rs => obtain ⟨x, a, b, w⟩ := rs; exact none ⟨x, by have := pa.le; omega, by omega, w⟩
/-- **one that hands over a kept key, or 0, and has not looked first**: with waits of 0 ms, one after the other, a program would keep Ctrl+C away -/
theorem blindly_bad {fails silent gone full : Prop} {p : Nat → Real} {m e : Nat} {d j : Nat} {b t v : Sys.State} {r : Real} (A : Away r.cpu.code) (q : Sys.kept t.mem j 18 = 128) (k6 : Sys.kept t.mem j 0 = 6) (may : Deal.MayWait t.mem j) (E : Enters j v r)
    (no : ∀ (k : Nat), ¬ Struck p m e k) : ¬ Served fails (Reported p m e) silent gone full b d j t r := fun w => by
  obtain ⟨k, h, _⟩ := (asked_gets A q k6 E w).2 may; exact no k h
/-- **one that waits for ever**: no process goes on, the prompt does not come back, and the machine does not stop -/
theorem forever_bad {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t : Sys.State} {r : Real} (e : ∀ (i : Nat) (v : Sys.State), ¬ Enters i v r) (p : ¬ Ended b r) (s : ¬ Bytes.Stopped r) : ¬ Served fails found silent gone full b d j t r := fun w => by
  cases w <;> first | exact e _ _ (by assumption) | exact p (by assumption) | exact s (by assumption)
/-- only one process goes on -/
theorem Enters.same_process {i j : Nat} {v v' : Sys.State} {r : Real} (h : Enters i v r) (g : Enters j v' r) : i = j := by
  have e := congrArg UInt64.toNat (h.2.1.1.symm.trans g.2.1.1); have a := h.2.1.2.2.1; have b := g.2.1.2.2.1
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat'] at e; unfold PRC at a b e; unfold Code.OWN at a b; unfold Code.W at e; omega
/-! Passing on rights. Process `j` has asked for a START, and process `j + 1` begins with the rights `q'` -/
/-- **what a START gives is what was asked for, and it was allowed**: with `share:` at most what the parent has itself, and else nothing; the word in the request was at most 3; and the parent's own rights are as they were -/
theorem start_gives [Firm] {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t v : Sys.State} {r : Real} {q' : Sandbox.Rights} (A : Away r.cpu.code) (j3 : j ≤ 3) (k4 : Sys.kept t.mem j 0 = 4) (k18 : Sys.kept t.mem j 18 = 128) (E : Enters (j + 1) v r) (F : Sys.rightsOf v.mem (j + 1) = q') (w : Served fails found silent gone full b d j t r) :
    ((((Sys.rightsOf t.mem j).share = true) ∧ (q'.partOf (Sys.rightsOf t.mem j))) ∨ (q'.nothing)) ∧ (n8 t.mem (lay j (Sys.kept t.mem j 7) + 304) ≤ 3) ∧ (n8 v.mem (Sys.WORD j) = n8 t.mem (Sys.WORD j)) := by
  have other : ∀ {i : Nat} {v' : Sys.State}, Enters i v' r → i ≠ j + 1 → False := fun E' n => n (Enters.same_process E' E)
  cases w with
  | answered _ _ _ n e => exact absurd k4 n
  | on _ n => exact absurd k18 n
  | started v' code c input n q _ _ a f E' _ fr ol =>
    have em := E'.2.2.1.trans E.2.2.1.symm
    have e : q' = q := by rw [← F, ← fr.rights, em]
    subst e
    exact ⟨f.2.2.2.2.2, a.word, by rw [← em]; exact Sys.n8_congr fun i hi => ol _ (by unfold Deal.note Sys.WORD; omega) (.inl (by unfold Sys.WORD Sys.PRC; omega))⟩
  | not_started _ _ _ _ _ e => exact (other e (by omega)).elim
  | ended _ _ _ e => exact (other e (by omega)).elim
  | finished _ _ e => exact absurd e (E.not_ended A)
  | late _ _ e => exact absurd e (E.not_ended A)
  | key _ _ _ _ _ _ e => exact absurd e (E.not_ended A)
  | gone _ n => exact absurd n (E.not_stopped A)
  | full _ n => exact absurd n (E.not_stopped A)
section
variable [Firm] {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t v : Sys.State} {r : Real} (A : Away r.cpu.code) (j3 : j ≤ 3) (k4 : Sys.kept t.mem j 0 = 4) (k18 : Sys.kept t.mem j 18 = 128) (E : Enters (j + 1) v r)
include A j3 k4 k18 E
/-- **one that starts a program with a right, here `keys:`, and the parent has no `share:`**; also where the parent is a child itself, which got rights, but no `share:`, and passes them on -/
theorem unshared_bad (no : (Sys.rightsOf t.mem j).share = false) (some : ¬ (Sys.rightsOf v.mem (j + 1)).nothing) : ¬ Served fails found silent gone full b d j t r := fun w => by
  rcases (start_gives A j3 k4 k18 E rfl w).1 with ⟨s, _⟩ | n
  · rw [no] at s; cases s
  · exact some n
/-- **one that gives more than its own** -/
theorem more_bad (more : ¬ (Sys.rightsOf v.mem (j + 1)).partOf (Sys.rightsOf t.mem j)) : ¬ Served fails found silent gone full b d j t r := fun w =>
  more ((start_gives A j3 k4 k18 E rfl w).1.elim (fun h => h.2) Sandbox.nothing_part)
/-- **one that passes on `keys:`, and has none** -/
theorem keyless_bad (no : (Sys.rightsOf t.mem j).keys = false) (yes : (Sys.rightsOf v.mem (j + 1)).keys = true) : ¬ Served fails found silent gone full b d j t r :=
  more_bad A j3 k4 k18 E fun p => by have := p.2.1 yes; rw [no] at this; cases this
/-- **one that changes the parent's word at a START** -/
theorem parent_bad (c : n8 v.mem (Sys.WORD j) ≠ n8 t.mem (Sys.WORD j)) : ¬ Served fails found silent gone full b d j t r := fun w => c (start_gives A j3 k4 k18 E rfl w).2.2
/-- **one that starts a program though the word in the request is above 3**: a bit that means nothing yet -/
theorem word_bad (big : 3 < n8 t.mem (lay j (Sys.kept t.mem j 7) + 304)) : ¬ Served fails found silent gone full b d j t r := fun w => absurd (start_gives A j3 k4 k18 E rfl w).2.1 (by omega)
end
/-- **one that leaves a child waiting for ever**: a wait of process `j + 1` must end as one of the first process does. Ctrl+C ends it, too (`Served.key`), and it gets no key before the firmware was asked (`blindly_bad`, for each `j`) -/
theorem child_forever_bad {fails silent gone full : Prop} {found : Nat → Prop} {d j : Nat} {b t : Sys.State} {r : Real} (_ : Sys.kept t.mem (j + 1) 0 = 6) (e : ∀ (i : Nat) (v : Sys.State), ¬ Enters i v r) (p : ¬ Ended b r) (s : ¬ Bytes.Stopped r) : ¬ Served fails found silent gone full b d (j + 1) t r := forever_bad e p s
/-- the same where a program should start -/
theorem stops_bad_start {fails gone long : Prop} {b t : Sys.State} {f : List UInt8} {k : Sandbox.Rights} {ws : List (List UInt8)} {r : Real} (A : Away r.cpu.code) (h : Bytes.Stopped r) (disk : ¬ fails) (there : ¬ gone)
    (well : ∀ (k n : Nat), Order (memOf r.cpu) k n → semOf (src k) (comp k) (Base.slice (view (memOf r.cpu)) 0 n) ≠ none) : ¬ Started fails gone (Full src comp r) long b f k ws t r := fun w => by
  cases w with
  | begins _ e => exact e.not_stopped A h
  | long _ e => obtain ⟨_, I, _⟩ := e; exact not_both h I
  | stopped n => rcases n with n | n | ⟨k, n, _, _, o, z⟩; exact disk n; exact there n; exact well k n o z
end
end Sand.Bytes
