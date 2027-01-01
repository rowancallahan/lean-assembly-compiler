-- SPDX-License-Identifier: GPL-2.0-only
import One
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
theorem cells (B : Sys.Start b) (r : Sys.Rounds b t) : ((Sys.g t.next 14).toNat = n8 t.mem (CEL + 112)) ∧ (n8 t.mem (CEL + 112) ≤ 3) ∧ ((Sys.g t.next 4).toNat = phase t) ∧ ((Sys.g t.next 9).toNat = n8 t.mem (CEL + 72)) := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  exact ⟨Sys.cell G 14 (by decide), G.inv.who, Sys.cell G 4 (by decide), Sys.cell G 9 (by decide)⟩
/-- `rg_kept` (Asking.lean) for each process -/
theorem rg_any (B : Sys.Start b) (r : Sys.Rounds b t) (f : phase t = 8 ∨ phase t = 12) (k : UInt64) (hk : k.toNat < 58) : (Sys.rg t.next k).toNat = Sys.kept t.mem (n8 t.mem (CEL + 112)) k.toNat := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  generalize hj : n8 t.mem (CEL + 112) = j
  have e : (512 + 8 * k).toNat = 512 + 8 * k.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have sh : Sys.shows (n8 t.mem (CEL + 32)) (n8 t.mem (CEL + 112)) = (PRC j + 832, 464) := by rw [hj]; unfold Sys.shows; exact if_pos f
  unfold Sys.rg Sys.kept; rw [Sys.l8_look _ _ (by omega), e]
  refine Sys.n8_congr fun i hi => ?_
  have := G.shown (8 * k.toNat + i) (by rw [sh]; show _ < 464; omega); rw [sh] at this
  rw [show 512 + 8 * k.toNat + i = 512 + (8 * k.toNat + i) by omega, this]; congr 1; show PRC j + 832 + (8 * k.toNat + i) = _; omega
end
/-! ## Which records there are -/
section
variable [Pr : Progs] [F : Firm]
theorem flat_cut : ∀ (l : List Sys.Rec) (o r : List UInt8), l.flatMap Sys.enc = o ++ r → o.length % 16 = 0 → ∃ (l1 l2 : List Sys.Rec), (l = l1 ++ l2) ∧ (o = l1.flatMap Sys.enc) ∧ (r = l2.flatMap Sys.enc)
  | [], o, r, e, _ => by obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm; exact ⟨[], [], rfl, rfl, rfl⟩
  | x :: l, o, r, e, h => by
    have lx : (Sys.enc x).length = 16 := Sys.enc_length x
    rcases Nat.eq_zero_or_pos o.length with z | z
    · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at e; exact ⟨[], x :: l, rfl, List.eq_nil_of_length_eq_zero z, e.symm⟩
    · rw [List.flatMap_cons] at e
      have e1 : Sys.enc x = o.take 16 := by have := congrArg (List.take 16) e; rwa [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), List.take_append_of_le_length (by omega)] at this
      have e2 : l.flatMap Sys.enc = o.drop 16 ++ r := by
        have := congrArg (List.drop 16) e; rwa [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append, List.drop_append_of_le_length (by omega)] at this
      obtain ⟨l1, l2, a, c, d⟩ := flat_cut l _ r e2 (by rw [List.length_drop]; omega)
      exact ⟨x :: l1, l2, by rw [a]; rfl, by rw [List.flatMap_cons, ← c, e1, List.take_append_drop], d⟩
/-- the kind of the first record -/
theorem kind_of {l : List Sys.Rec} {r : List UInt8} (e : r = l.flatMap Sys.enc) (k : Base.nat4 r 12 = 9) (small : ∀ x ∈ l, x.1.toNat ≤ 16) : ∃ (x : Sys.Rec) (l' : List Sys.Rec), (l = x :: l') ∧ (x.1 = 9) := by
  cases l with
  | nil => rw [e] at k; exact absurd k (by decide)
  | cons x l' =>
    refine ⟨x, l', rfl, UInt64.toNat_inj.1 ?_⟩
    have h : r.take 16 = Sys.enc x := by rw [e, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
    obtain ⟨_, _, _, a3⟩ := nat4_enc h; have := small x (by simp); rw [k] at a3; show x.1.toNat = 9; omega
/-- at most one record 9: so there is one place for it -/
theorem one_nine {L : Prop} {x : List UInt8} {o1 r1 o2 r2 : List UInt8} (sz : Sys.Takes.Sized L x 1 (o1 ++ r1)) (e : o1 ++ r1 = o2 ++ r2) (h1 : o1.length % 16 = 0) (h2 : o2.length % 16 = 0) (k1 : Base.nat4 r1 12 = 9) (k2 : Base.nat4 r2 12 = 9) : o1 = o2 ∧ r1 = r2 := by
  obtain ⟨l, e1, fit, ct⟩ := sz
  have small : ∀ x ∈ l, x.1.toNat ≤ 16 := fun x h => (fit x h).1.2.1
  obtain ⟨a1, c1, q1, q2, q3⟩ := flat_cut l o1 r1 e1.symm h1
  obtain ⟨a2, c2, w1, w2, w3⟩ := flat_cut l o2 r2 (e1.symm.trans e) h2
  obtain ⟨x1, t1, z1, n1⟩ := kind_of q3 k1 fun x h => small x (by rw [q1]; simp [h])
  obtain ⟨x2, t2, z2, n2⟩ := kind_of w3 k2 fun x h => small x (by rw [w1]; simp [h])
  subst z1; subst z2
  have same : a1 = a2 := by
    rcases List.append_eq_append_iff.1 (q1.symm.trans w1) with ⟨y, y1, y2⟩ | ⟨y, y1, y2⟩
    · cases y with
      | nil => simpa using y1.symm
      | cons u y => rw [q1, y2] at ct; rw [List.cons_append, List.cons.injEq] at y2; rw [← y2.1, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons] at ct; simp [n1, n2] at ct; omega
    · cases y with
      | nil => simpa using y1
      | cons u y => rw [w1, y2] at ct; rw [List.cons_append, List.cons.injEq] at y2; rw [← y2.1, List.countP_append, List.countP_append, List.countP_cons, List.countP_cons] at ct; simp [n1, n2] at ct; omega
  have oo : o1 = o2 := by rw [q2, w2, same]
  subst oo; exact ⟨rfl, List.append_cancel_left e⟩
/-- records that were done without a process have no record 9 -/
theorem heeds_none {bad : Prop} {D : Nat} {o : List UInt8} {s t : Sys.State} {l : List Files.Order} (h : Sys.Heeds bad D o s t l) : ∀ (a r : List UInt8), o = a ++ r → a.length % 16 = 0 → Base.nat4 r 12 ≠ 9 := by
  induction h with
  | nil => intro a r e _; obtain ⟨_, rfl⟩ := List.append_eq_nil_iff.1 e.symm; decide
  | @snoc o c s t u l h1 lc n _ _ _ ih =>
    intro a r e ha k
    rcases List.append_eq_append_iff.1 e with ⟨y, y1, y2⟩ | ⟨y, y1, y2⟩
    · -- the record is in the last piece
      have : y.length % 16 = 0 := by have q := congrArg List.length y1; rw [List.length_append] at q; have w := Sys.log_whole h1.log; omega
      have ly := congrArg List.length y2; rw [List.length_append, lc] at ly
      rcases Nat.eq_zero_or_pos y.length with z | z
      · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at y2; rw [y2] at n lc
        have := field_nat r 3 (by decide); rw [List.take_of_length_le (by omega)] at this; exact n (this.trans k)
      · have : r = [] := List.eq_nil_of_length_eq_zero (by omega); rw [this] at k; exact absurd k (by decide)
    · have yl : y.length % 16 = 0 := by have q := congrArg List.length y1; rw [List.length_append] at q; have w := Sys.log_whole h1.log; omega
      rcases Nat.eq_zero_or_pos y.length with z | z
      · rw [List.eq_nil_of_length_eq_zero z, List.nil_append] at y2; rw [y2] at k
        have := field_nat c 3 (by decide); rw [List.take_of_length_le (by omega)] at this; exact n (this.trans k)
      · refine ih a y y1 ha ?_
        have : y.take 16 = r.take 16 := by rw [y2, List.take_append_of_le_length (by omega)]
        have f1 := field_nat y 3 (by decide); have f2 := field_nat r 3 (by decide); rw [this] at f1; exact f1.symm.trans (f2.trans k)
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
/-- what comes of one round, at step `e`: process `i` is about to go on, and `o` are the records before that; or the next round begins; or the machine has stopped, and why -/
inductive Lapped (src : Nat → List UInt8) (comp : Nat → CompiledA) (b t : Sys.State) (fails gone : Prop) (r : Real) : Prop
  | ring (i : Nat) (v : Sys.State) (o w : List UInt8) (l : List Files.Order) : i < 4 → Enters i v r → Sys.m t.next = o ++ w → o.length % 16 = 0 → (Base.nat4 w 12 = 9 ∧ Base.nat4 w 0 = PRC i) → Sys.Heeds fails (n8 t.mem (CEL + 72)) o t v l → Lapped src comp b t fails gone r
  | turn (t' : Sys.State) (l : List Files.Order) : Sys.Round t t' → Stands b t' r → (t'.disk = r.disks) → Sys.Heeds fails (n8 t.mem (CEL + 72)) (Sys.m t.next) t t' l → Lapped src comp b t fails gone r
  | stop : Bytes.Stopped r → (gone ∨ Full src comp r) → Lapped src comp b t fails gone r
/-- **one round while a command runs** -/
theorem Believed.one_lap (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) {m : Nat} {b t : Sys.State} (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t)) :
    (Sys.Takes.Sized False t.next 1 (Sys.m t.next)) ∧ (n8 t.mem (CEL + 72) < 600) ∧ (∃ (e : Nat), (m ≤ e) ∧ (Lapped src comp b t (Failed p m e) (Gone p (n8 t.mem (CEL + 72)) m e) (p e))) := by
  obtain ⟨c, H, I⟩ := T
  have E := A.endless R
  obtain ⟨c14, l14, c4, c9⟩ := cells S H.rounds
  have sz : Sys.Takes.Sized False t.next 1 (Sys.m t.next) := Sys.Takes.run_sized (by rw [c14]; exact l14) (by rw [c4]; exact f) fun f8 => by
    rw [c4] at f8; obtain ⟨h1, h2, h3, h4, h5⟩ := A.came H f8
    have k := fun (k : UInt64) hk => rg_any S H.rounds (.inl f8) k hk
    unfold Sys.Takes.Came; rw [k 21 (by decide), k 18 (by decide)]; exact ⟨h1, h2, h3, h4, h5⟩
  have set : Sys.Sprung.Settled t := .inr (by unfold Sys.starting; unfold Sys.running at f; omega)
  obtain ⟨few, wh⟩ := H.ours set
  have low : Firm.disks ≤ 600 := H.home.few
  refine ⟨sz, by omega, ?_⟩
  letI Z : Hist := ⟨False, fun _ => False⟩
  have ne : Sys.m t.next ≠ [] := by
    rcases sys_long S H.rounds with l | ⟨q, l⟩
    · intro e; rw [e] at l; simp at l
    · rw [l]; unfold Sys.halt; rw [Sys.rcd_eq]; intro e; have := congrArg List.length e; rw [List.length_append, Sys.enc_length] at this; simp at this
  have here : (⟨view c.mem, (p m).disks, t.next⟩ : Sys.State) = t := (Sys.after_nil (Q := fun v => v = t) rfl) _ H.done
  have F := lap (L := False) S A.box sz c9 few wh (Sys.m t.next).length (by omega) ne H (by rw [here]; exact .nil t)
  obtain ⟨e, Z', l', c', h1, le, h2, h3⟩ := flow_hits A.programs A.away E m F m (Nat.le_refl m) ⟨False.elim, fun _ => False.elim⟩ I rfl
  rcases h2 with ⟨i, o, w, l, hi, ⟨r0, r1, r2, r3, r4⟩, h4, h5, ⟨k9, ka, _⟩, h6⟩ | ⟨y, l, rfl, h4, h5, h6⟩ | ⟨h4, h5⟩
  · -- one step more: the jump to around.S
    subst r0
    obtain ⟨s', q1, q2, L, _⟩ := to_far h3 (E.code e) r2 (by decide +kernel)
    obtain ⟨e', g1, g2, g3⟩ := goes_on A.away E q1 rfl
    have L' : Like c' (cpuOf (p e').cpu) := by rw [g2]; exact L
    have mm : memOf (p e').cpu = c'.mem := L'.mem.symm
    refine ⟨e', by omega, .ring i ⟨view c'.mem, (p e).disks, t.next⟩ o w l hi ⟨by rw [g2]; exact q2.trans r1, ⟨(L'.reg 1 (by decide)).symm.trans r3, (L'.reg 2 (by decide)).symm.trans r4, ?_, ?_⟩, by rw [mm], g3.symm⟩ h4 h5 ⟨k9, ka⟩ (h6.later (le.trans (so_le p m g1)).1)⟩
    · unfold Sys.PRC Code.OWN; omega
    · unfold Sys.TAB Code.OWN; omega
  · exact ⟨e, h1, .turn _ l h4 ⟨c', h6, h3⟩ rfl (h5.later le.1)⟩
  · refine ⟨e, h1, .stop ⟨l', c', h4, h3⟩ ?_⟩
    rcases h5 with h5 | h5 | ⟨k, n, h6, h7, h8, h9⟩
    · exact h5.1.elim
    · exact .inl (le.2 _ h5)
    · rw [← h3.mem] at h8 h9; exact .inr ⟨k, n, h6, h7, h8, A.poor k h6 _ (by rw [Base.slice_len]; exact h7) h9⟩
/-- where a piece of our code stands follows from its length -/
theorem where_is {s : X86KState} {x : _root_.Code.Ins} {l : List _root_.Code.Ins} {c : Cpu} (I : Is s (x :: l) c) : ((all.drop (all.length - (l.length + 1))).head?.map fun q => Int64.ofNat q.1) = some s.core.pc := by
  obtain ⟨pre, p, h1, h2⟩ := I.code
  have ln : ∀ (l : List _root_.Code.Ins) (p : Nat), (_root_.Code.places p l).length = l.length := fun l => by induction l with | nil => intro p; rfl | cons x l ih => intro p; rw [_root_.Code.places, List.length_cons, List.length_cons, ih]
  rw [h1, List.length_append, ln, List.length_cons, Nat.add_sub_cancel, List.drop_left, _root_.Code.places, h2]; rfl
def spotOf (l : List _root_.Code.Ins) : Option Int64 := (all.drop (all.length - l.length)).head?.map fun q => Int64.ofNat q.1
theorem apart : ((behind Code.loop).head?.isSome) ∧ ((behind Code.stop).head?.isSome) ∧ ((behind Code.dead).head?.isSome) ∧ (spotOf (behind Code.loop) ≠ spotOf (behind Code.stop)) ∧ (spotOf (behind Code.loop) ≠ spotOf (behind Code.dead)) := by decide +kernel
theorem spot_is {s : X86KState} {l : List _root_.Code.Ins} {c : Cpu} (I : Is s l c) (h : l.head?.isSome) : spotOf l = some s.core.pc := by
  cases l with
  | nil => cases h
  | cons x l => exact where_is I
/-- a machine that has stopped is not at the head of the loop -/
theorem not_both {r : Real} {c : Cpu} (S : Bytes.Stopped r) (I : Is r.cpu (behind Code.loop) c) : False := by
  obtain ⟨l, c', ⟨o, _⟩, I'⟩ := S; obtain ⟨a1, a2, a3, a4, a5⟩ := apart
  rcases o with rfl | rfl
  · exact a4 ((spot_is I a1).trans (spot_is I' a2).symm)
  · exact a5 ((spot_is I a1).trans (spot_is I' a3).symm)
/-! ## The same, with what `Deal.Rounds` says of the round -/
variable {b t : Sys.State} {m : Nat}
theorem enc_nine (i : Nat) (hi : i < 4) (c : List UInt8) : (Base.nat4 (Sys.enc (9, UInt64.ofNat (PRC i), UInt64.ofNat (TAB i), 0) ++ c) 12 = 9) ∧ (Base.nat4 (Sys.enc (9, UInt64.ofNat (PRC i), UInt64.ofNat (TAB i), 0) ++ c) 0 = PRC i) := by
  have h : (Sys.enc (9, UInt64.ofNat (PRC i), UInt64.ofNat (TAB i), 0) ++ c).take 16 = Sys.enc (9, UInt64.ofNat (PRC i), UInt64.ofNat (TAB i), 0) := by rw [List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
  obtain ⟨a0, _, _, a3⟩ := nat4_enc h
  refine ⟨a3, a0.trans ?_⟩; dsimp only; rw [UInt64.toNat_ofNat']; unfold Sys.PRC; omega
/-- process `i` goes on in this round: at step `e` it does, or the machine has stopped -/
theorem Believed.goes_on (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t)) {i : Nat} (hi : i < 4) {post : Prop → Sys.State → Prop} (g : GoesOn t i post) :
    ∃ (e : Nat), (m < e) ∧ ((∃ (v : Sys.State), (Enters i v (p e)) ∧ (post (Failed p m e) v)) ∨ ((Bytes.Stopped (p e)) ∧ (Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)))) := by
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
  rcases h2 with ⟨i', v, o', w, l, hi', E1, h4, h5, ⟨k9, ka⟩, h6⟩ | ⟨t', l, _, _, _, h6⟩ | ⟨h4, h5⟩
  · obtain ⟨rfl, rfl⟩ := one_nine (h4 ▸ sz) (h4.symm.trans g1) h5 g2 k9 k1
    obtain rfl : i' = i := by have := ka.symm.trans k2; unfold Sys.PRC at this; omega
    exact ⟨e, ne rfl (.inr ⟨_, _, E1⟩), .inl ⟨v, E1, g3 _ _ _ h6⟩⟩
  · exact absurd k1 (heeds_none h6 _ _ g1 g2)
  · exact ⟨e, ne rfl (.inl h4), .inr ⟨h4, h5⟩⟩
/-- no process goes on in this round: the next round begins, or the machine has stopped -/
theorem Believed.next_round (A : Believed P phys src comp N s) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t)) (g : NoRing t) :
    ∃ (e : Nat), (m ≤ e) ∧ ((∃ (t' : Sys.State), (Sys.Round t t') ∧ (Stands b t' (p e)) ∧ (t'.disk = (p e).disks)) ∨ ((Bytes.Stopped (p e)) ∧ (Gone p (n8 t.mem (CEL + 72)) m e ∨ Full src comp (p e)))) := by
  obtain ⟨_, _, e, h1, h2⟩ := A.one_lap R S T f
  rcases h2 with ⟨i', v, o', w, l, hi', E1, h4, h5, ⟨k9, _⟩, h6⟩ | ⟨t', l, h3, h4, h5, _⟩ | ⟨h4, h5⟩
  · obtain ⟨l1, g1, g2⟩ := g; obtain ⟨a1, a2, q1, q2, q3⟩ := flat_cut l1 o' w (g1.symm.trans h4) h5
    cases a2 with
    | nil => rw [q3] at k9; exact absurd k9 (by decide)
    | cons x a2 =>
      have h : w.take 16 = Sys.enc x := by rw [q3, List.flatMap_cons, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]
      obtain ⟨_, _, _, a3⟩ := nat4_enc h
      exact absurd (a3.symm.trans k9) (g2 x (by rw [q1]; simp))
  · exact ⟨e, h1, .inl ⟨t', h3, h4, h5⟩⟩
  · exact ⟨e, h1, .inr ⟨h4, h5⟩⟩
end
end Sand.Bytes
