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
/-! ## What stays from one round to the next -/
theorem Stands.same {r : Real} (T : Stands b t r) : (t.mem = view (memOf r.cpu)) ∧ (t.disk = r.disks) ∧ (Sys.Rounds b t) := by
  obtain ⟨c, H, I⟩ := T
  have here : (⟨view c.mem, r.disks, t.next⟩ : Sys.State) = t := (Sys.after_nil (Q := fun v => v = t) rfl) _ H.done
  rw [I.mem, ← here]; exact ⟨rfl, rfl, by rw [here]; exact H.rounds⟩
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
theorem its_lies {w : Bool} {j a n i : Nat} (h : Deal.Its w a n) (hi : i < n) : MEM j ≤ lay j a + i ∧ lay j a + i < MEM j + 0x4000000 := by
  unfold Deal.Its at h; unfold Sys.lay; unfold Sys.MEM; split
  · omega
  split
  · omega
  split <;> omega
theorem slice_quiet {t1 : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {w : Bool} {a n : Nat} (h : Deal.Its w a n) : Sys.slice t1.mem (lay j a) n = Sys.slice t.mem (lay j a) n :=
  Sys.slice_ext fun i hi => Q.mem _ (by have := its_lies (j := j) h hi; unfold Sys.Fixed; unfold Sys.MEM at this; omega)
theorem says_quiet {t1 v : Sys.State} (Q : Sys.Quiet t t1) {j x : Nat} {but : Nat → Prop} (h : Deal.Says j t1 v x but) : Deal.Says j t v x but := ⟨h.1, fun i f a b => (h.2 i f a b).trans (Q.mem i f)⟩
/-- an answer to what `sys` sees after it has looked for a key is one to what it saw before -/
theorem right_quiet {t1 v : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {fails : Prop} {D : Nat} (h : Deal.Right fails D j t1 v) : Deal.Right fails D j t v := by
  have k0 := kept_quiet Q hj (k := 0) (by decide); have k6 := kept_quiet Q hj (k := 6) (by decide); have k7 := kept_quiet Q hj (k := 7) (by decide); have tb := row_quiet S r Q hj
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; rw [k0, k6, k7, tb] at h1 h2 h3; rw [k0, k6, k7] at h4 h6; rw [k0, tb] at h5; rw [Q.disk] at h1 h2 h3 h4 h5 h6
  refine ⟨fun a b c => ?_, fun a b c => ?_, fun a => ?_, fun a b c => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨q, w⟩ := h1 a b c; exact ⟨q, w.imp (fun w => ⟨says_quiet Q w.1, w.2⟩) fun w => ⟨w.1, says_quiet Q w.2.1, w.2.2⟩⟩
  · obtain ⟨q, w⟩ := h2 a b c; rw [slice_quiet Q hj c] at w; exact ⟨q, w.imp (fun w => ⟨says_quiet Q w.1, w.2⟩) fun w => ⟨w.1, says_quiet Q w.2⟩⟩
  · obtain ⟨q, w⟩ := h3 a; exact ⟨q, says_quiet Q w⟩
  · obtain ⟨q, w⟩ := h4 a b c; exact ⟨q, says_quiet Q w⟩
  · obtain ⟨q, w⟩ := h5 a; refine ⟨q, ?_⟩; split at w
    · rename_i e; rw [if_pos e]; exact says_quiet Q w
    · rename_i e; rw [if_neg e]; exact w.imp (says_quiet Q) (says_quiet Q)
  · obtain ⟨q, e, a1, a2, w⟩ := h6 a; exact ⟨q, e, a1, a2, says_quiet Q w⟩
theorem asked_quiet {t1 : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {code c input n : Nat} {q : Sandbox.Rights} : Deal.Asked j t1.mem code c input n q ↔ Deal.Asked j t.mem code c input n q := by
  have k7 := kept_quiet Q hj (k := 7) (by decide)
  have same : Deal.Its false (Sys.kept t.mem j 7) 304 → ∀ (i : Nat), i < 304 → t1.mem (lay j (Sys.kept t.mem j 7) + i) = t.mem (lay j (Sys.kept t.mem j 7) + i) := fun h i hi => Q.mem _ (by have := its_lies (j := j) h hi; unfold Sys.Fixed; unfold Sys.MEM at this; omega)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; rw [k7] at h1 h2 h3 h4; have e := same h1
    have cell : ∀ (x : Nat), x + 8 ≤ 304 → n8 t1.mem (lay j (Sys.kept t.mem j 7) + x) = n8 t.mem (lay j (Sys.kept t.mem j 7) + x) := fun x hx => Sys.n8_congr fun i hi => by rw [Nat.add_assoc]; exact e (x + i) (by omega)
    obtain ⟨w1, w2⟩ := Sys.table_congr (m := t1.mem) (m' := t.mem) (fun i hi => by rw [Nat.add_assoc]; exact e (32 + i) (by omega)) h3
    refine ⟨h1, ⟨?_, ?_, ?_, ?_⟩, w2, w1.symm.trans h4⟩
    · rw [← h2.1]; exact (cell 0 (by omega)).symm
    · rw [← h2.2.1]; exact (cell 8 (by omega)).symm
    · rw [← h2.2.2.1]; exact (cell 16 (by omega)).symm
    · rw [← h2.2.2.2]; exact (cell 24 (by omega)).symm
  · rintro ⟨h1, h2, h3, h4⟩; have e := same h1
    have cell : ∀ (x : Nat), x + 8 ≤ 304 → n8 t1.mem (lay j (Sys.kept t.mem j 7) + x) = n8 t.mem (lay j (Sys.kept t.mem j 7) + x) := fun x hx => Sys.n8_congr fun i hi => by rw [Nat.add_assoc]; exact e (x + i) (by omega)
    obtain ⟨w1, w2⟩ := Sys.table_congr (m := t.mem) (m' := t1.mem) (fun i hi => by rw [Nat.add_assoc]; exact (e (32 + i) (by omega)).symm) h3
    refine ⟨by rw [k7]; exact h1, ?_, by rw [k7]; exact w2, by rw [k7]; exact w1.symm.trans h4⟩
    rw [k7]; exact ⟨(cell 0 (by omega)).trans h2.1, (cell 8 (by omega)).trans h2.2.1, (cell 16 (by omega)).trans h2.2.2.1, (cell 24 (by omega)).trans h2.2.2.2⟩
theorem fine_quiet {t1 : Sys.State} (S : Sys.Start b) (r : Sys.Rounds b t) (Q : Sys.Quiet t t1) {j : Nat} (hj : j ≤ 3) {code c input n : Nat} {q : Sandbox.Rights} : Deal.Fine j t1.mem code c input n q ↔ Deal.Fine j t.mem code c input n q := by
  unfold Deal.Fine; rw [row_quiet S r Q hj]
theorem quiet_trans {t1 v : Sys.State} (Q : Sys.Quiet t t1) (Q' : Sys.Quiet t1 v) : Sys.Quiet t v := ⟨fun i h => (Q'.mem i h).trans (Q.mem i h), Q'.disk.trans Q.disk⟩
theorem older_quiet {t1 v : Sys.State} (Q : Sys.Quiet t t1) {j : Nat} (hj : j < 3) (h : Deal.Older j t1 v) : Deal.Older j t v := fun i n w => (h i n w).trans (Q.mem i (by unfold Sys.Fixed; unfold Sys.PRC Sys.TAB Sys.MEM at w; omega))
/-- what the machine has done wrong since a later step, it has done since an earlier one -/
theorem gone_from {D m m' e : Nat} (h : m ≤ m') (g : Gone p D m' e) : Gone p D m e := by obtain ⟨i, a, w⟩ := g; exact ⟨i, by omega, w⟩
theorem failed_from {m m' e : Nat} (h : m ≤ m') (g : Failed p m' e) : Failed p m e := by obtain ⟨i, a, w⟩ := g; exact ⟨i, by omega, w⟩
theorem right_from {f f' : Prop} (h : f → f') {D j : Nat} {t v : Sys.State} (g : Deal.Right f D j t v) : Deal.Right f' D j t v := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := g
  refine ⟨fun a b c => ?_, fun a b c => ?_, h3, h4, h5, h6⟩
  · obtain ⟨q, w⟩ := h1 a b c; exact ⟨q, w.imp id fun w => ⟨h w.1, w.2⟩⟩
  · obtain ⟨q, w⟩ := h2 a b c; exact ⟨q, w.imp id fun w => ⟨h w.1, w.2⟩⟩
/-! ## The cases -/
/-- how a command can come back to the prompt -/
def Back (src : Nat → List UInt8) (comp : Nat → CompiledA) (b t : Sys.State) (gone : Prop) (r : Real) : Prop := ((Ended b r) ∧ (r.disks = t.disk)) ∨ ((Bytes.Stopped r) ∧ (gone ∨ Full src comp r))
theorem running_of {n : Nat} (h : n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 19) : Sys.running n := h
/-- the command is over: two rounds later the prompt is back -/
theorem Believed.over (A : Believed P phys src comp N s) (DR : Deal.Rounds) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (T : Stands b t (p m)) (f : Sys.running (phase t))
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
    obtain ⟨n1, w1⟩ := DR.prompt b t1 S T1.same.2.2 p1
    obtain ⟨e2, l2, ⟨t2, r2, T2, _⟩ | ⟨h1, h2⟩⟩ := A.next_round R S T1 (by rw [p1]; exact running_of (by omega)) n1
    · obtain ⟨p2, d2⟩ := w1 _ r2; obtain ⟨c, H, I⟩ := id T2
      have E : Ended b (p e2) := ⟨c, I, t2, H, p2⟩
      exact ⟨e2, strict (by omega) (.inl E), .inl ⟨E, T2.same.2.1.symm.trans (d2.trans d1)⟩⟩
    · rw [nine S T.same.2.2 f r1] at h2; exact ⟨e2, strict (by omega) (.inr h1), .inr ⟨h1, h2.imp (gone_from l1) id⟩⟩
  · exact ⟨e1, strict l1 (.inr h1), .inr ⟨h1, h2⟩⟩
/-- a request of process `j`, seen by `sys` in the state `t1`; before that, `sys` may have looked for a key -/
theorem Believed.answer (A : Believed P phys src comp N s) (DR : Deal.Rounds) (R : ∀ (n : Nat), Run N s d n p) (S : Sys.Start b) (r0 : Sys.Rounds b t) {t1 : Sys.State} {m0 j : Nat} (hm : m0 ≤ m) (T : Stands b t1 (p m)) (hj : j ≤ 3) (Q : Sys.Quiet t t1)
    (as : Deal.Asks b t1 j) (k18 : Sys.kept t.mem j 18 = 128) (f : Sys.running (phase t1)) :
    ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) := by
  have low := (A.one_lap R S T f).2.1
  have mod : n8 t1.mem (CEL + 72) % 4294967296 = n8 t1.mem (CEL + 72) := Nat.mod_eq_of_lt (by omega)
  have k0 := kept_quiet Q hj (k := 0) (by decide); have k7 := kept_quiet Q hj (k := 7) (by decide); have k18' := kept_quiet Q hj (k := 18) (by decide)
  have bad : ∀ {e : Nat} {D : Nat}, D = n8 t1.mem (CEL + 72) → m < e → Bytes.Stopped (p e) ∧ (Gone p D m e ∨ Full src comp (p e)) → ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) := fun {e D} eD l h => by
    subst eD; exact ⟨e, l, h.2.elim (fun g => .gone (gone_from hm g) h.1) fun g => .full g h.1⟩
  -- an answer
  have says : ∀ {post : Prop → Sys.State → Prop}, Sys.kept t1.mem j 0 ≠ 0 → Sys.kept t1.mem j 0 ≠ 4 → GoesOn t1 j post → (∀ (bd : Prop) (v : Sys.State), post bd v → Deal.Right bd (n8 t1.mem (CEL + 72)) j t1 v) →
      ∃ (e : Nat), (m < e) ∧ (Served (Failed p m0 e) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e)) := fun n0 n4 g w => by
    obtain ⟨e, l, ⟨v, E1, h⟩ | h⟩ := A.goes_on R S T f (by omega) g
    · exact ⟨e, l, .answered v k18 (by rw [← k0]; exact n0) (by rw [← k0]; exact n4) E1 (right_from (failed_from hm) (right_quiet S r0 Q hj (w _ _ h)))⟩
    · exact bad rfl l h
  by_cases c0 : Sys.kept t1.mem j 0 = 0
  · by_cases z : j = 0
    · obtain ⟨e, l, h | h⟩ := A.over DR R S T f (DR.over b t1 j S T.same.2.2 as.who (.inl ⟨z, .inl ⟨as, c0⟩⟩))
      · exact ⟨e, l, .finished z (.inl ⟨k18, by rw [← k0]; exact c0⟩) h.1 (h.2.trans Q.disk)⟩
      · exact bad rfl l h
    · obtain ⟨e, l, ⟨v, E1, h1, h2, h3, h4⟩ | h⟩ := A.goes_on R S T f (by omega) (DR.ended b t1 j S T.same.2.2 as.who (by omega) as.ring (.inl ⟨as, c0⟩))
      · refine ⟨e, l, .ended v (by omega) (.inl ⟨k18, by rw [← k0]; exact c0⟩) E1 (h1.trans Q.disk) h2 (by rw [h3, k18', k7]) fun i a x y => (h4 i a x y).trans (Q.mem i ?_)⟩
        unfold Sys.Fixed; unfold Sys.PRC Sys.MEM at a; omega
      · exact bad rfl l h
  by_cases c4 : Sys.kept t1.mem j 0 = 4
  · by_cases w : ∃ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j t1.mem code c input n q ∧ Deal.Fine j t1.mem code c input n q
    · obtain ⟨code, c, input, n, q, w1, w2⟩ := w
      obtain ⟨g1, g2⟩ := DR.start b t1 j code c input n q as c4 w1 w2
      obtain ⟨e1, l1, ⟨t2, r2, T2, _⟩ | h⟩ := A.next_round R S T f g1
      · obtain ⟨p2, g3⟩ := g2 _ r2
        have j3 : j < 3 := w2.1
        obtain ⟨e, l, ⟨v, E1, h1, h2, h3⟩ | h⟩ := A.goes_on R S T2 (by rw [p2]; exact running_of (by omega)) (by omega) g3
        · rw [slice_quiet Q hj w2.2.1, slice_quiet Q hj w2.2.2.1] at h2
          exact ⟨e, by omega, .started v code c input n q k18 (by rw [← k0]; exact c4) ((asked_quiet Q hj).1 w1) ((fine_quiet S r0 Q hj).1 w2) E1 (h1.trans Q.disk) h2 (older_quiet Q j3 h3)⟩
        · rw [nine S T.same.2.2 f r2] at h; exact bad rfl (by omega) ⟨h.1, h.2.imp (gone_from l1) id⟩
      · refine bad rfl ?_ h
        rcases Nat.lt_or_eq_of_le l1 with l | l
        · exact l
        · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h.1 I).elim
    · have no : ∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j t1.mem code c input n q → ¬ Deal.Fine j t1.mem code c input n q := fun code c input n q a f => w ⟨code, c, input, n, q, a, f⟩
      have no' : ∀ (code c input n : Nat) (q : Sandbox.Rights), Deal.Asked j t.mem code c input n q → ¬ Deal.Fine j t.mem code c input n q := fun code c input n q a f => no code c input n q ((asked_quiet Q hj).2 a) ((fine_quiet S r0 Q hj).2 f)
      have fin : ∀ {e : Nat} {v : Sys.State}, Enters j v (p e) → (v.disk = t1.disk) ∧ (∃ (x : Nat), (0 < x) ∧ (x < 4096) ∧ Deal.Says j t1 v (Deal.err x) (Deal.note j)) → Served (Failed p m0 e) (Gone p (n8 t1.mem (CEL + 72)) m0 e) (Full src comp (p e)) b (n8 t1.mem (CEL + 72)) j t (p e) := fun {e v} E1 ⟨h1, x, h2, h3, h4⟩ =>
        .not_started v x k18 (by rw [← k0]; exact c4) no' E1 (h1.trans Q.disk) h2 h3 (says_quiet Q h4)
      rcases DR.not_start b t1 j as c4 no with g | ⟨g1, g2⟩
      · obtain ⟨e, l, ⟨v, E1, h⟩ | h⟩ := A.goes_on R S T f (by omega) g
        · exact ⟨e, l, fin E1 h⟩
        · exact bad rfl l h
      · obtain ⟨e1, l1, ⟨t2, r2, T2, _⟩ | h⟩ := A.next_round R S T f g1
        · obtain ⟨p2, g3⟩ := g2 _ r2
          obtain ⟨e, l, ⟨v, E1, h⟩ | h⟩ := A.goes_on R S T2 (by rw [p2]; exact running_of (by omega)) (by omega) g3
          · exact ⟨e, by omega, fin E1 h⟩
          · rw [nine S T.same.2.2 f r2] at h; exact bad rfl (by omega) ⟨h.1, h.2.imp (gone_from l1) id⟩
        · refine bad rfl ?_ h
          rcases Nat.lt_or_eq_of_le l1 with l | l
          · exact l
          · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h.1 I).elim
  by_cases c1 : Sys.kept t1.mem j 0 = 1
  · by_cases y : Sandbox.may (Sys.table t1.mem (ROW j)).read (Sys.kept t1.mem j 7)
    · by_cases i : Deal.Its true (Sys.kept t1.mem j 6) 512
      · refine says c0 c4 (DR.read b t1 j as c1 y i) fun bd v h => ?_
        rw [mod] at h; exact ⟨fun _ _ _ => h, fun e => by omega, fun e => by rcases e with e | e; exact absurd y e.2; omega, fun e => by omega, fun e => by omega, fun e => by rcases e with e | e | e | e; exact absurd i e.2; all_goals omega⟩
      · exact says c0 c4 (DR.other b t1 j as (.inl ⟨c1, i⟩)) fun bd v h => ⟨fun _ _ q => absurd q i, fun e => by omega, fun e => by rcases e with e | e; exact absurd y e.2; omega, fun e => by omega, fun e => by omega, fun _ => h⟩
    · refine says c0 c4 (DR.refused b t1 j as (.inl ⟨c1, y⟩)) fun bd v h => ⟨fun _ q => absurd q y, fun e => by omega, fun _ => h, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, ?_⟩⟩
      have h := h.2; split at h
      · exact ⟨13, by decide, by decide, h⟩
      · exact ⟨14, by decide, by decide, h⟩
  by_cases c2 : Sys.kept t1.mem j 0 = 2
  · by_cases y : Sandbox.may (Sys.table t1.mem (ROW j)).write (Sys.kept t1.mem j 7)
    · by_cases i : Deal.Its false (Sys.kept t1.mem j 6) 512
      · refine says c0 c4 (DR.write b t1 j as c2 y i) fun bd v h => ?_
        rw [mod] at h; exact ⟨fun e => by omega, fun _ _ _ => h, fun e => by rcases e with e | e; omega; exact absurd y e.2, fun e => by omega, fun e => by omega, fun e => by rcases e with e | e | e | e; omega; exact absurd i e.2; all_goals omega⟩
      · exact says c0 c4 (DR.other b t1 j as (.inr (.inl ⟨c2, i⟩))) fun bd v h => ⟨fun e => by omega, fun _ _ q => absurd q i, fun e => by rcases e with e | e; omega; exact absurd y e.2, fun e => by omega, fun e => by omega, fun _ => h⟩
    · refine says c0 c4 (DR.refused b t1 j as (.inr ⟨c2, y⟩)) fun bd v h => ⟨fun e => by omega, fun _ q => absurd q y, fun _ => h, fun e => by omega, fun e => by omega, fun _ => ⟨h.1, ?_⟩⟩
      have h := h.2; split at h
      · exact ⟨13, by decide, by decide, h⟩
      · exact ⟨14, by decide, by decide, h⟩
  by_cases c3 : Sys.kept t1.mem j 0 = 3
  · by_cases i : Deal.Its false (Sys.kept t1.mem j 7) (Sys.kept t1.mem j 6) ∧ Sys.kept t1.mem j 6 ≤ 4096
    · exact says c0 c4 (DR.print b t1 j as c3 i.1 i.2) fun bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun _ _ _ => h, fun e => by omega, fun e => by rcases e with e | e | e | e; omega; omega; exact absurd i e.2; omega⟩
    · exact says c0 c4 (DR.other b t1 j as (.inr (.inr (.inl ⟨c3, i⟩)))) fun bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun _ q w => absurd ⟨q, w⟩ i, fun e => by omega, fun _ => h⟩
  by_cases c5 : Sys.kept t1.mem j 0 = 5
  · exact says c0 c4 (DR.flush b t1 j as c5) fun bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => h, fun e => by omega⟩
  · exact says c0 c4 (DR.other b t1 j as (.inr (.inr (.inr (by omega))))) fun bd v h => ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun _ => h⟩
/-- **`serves`**, from the rounds of `sys` -/
theorem Believed.serves (A : Believed P phys src comp N s) (DR : Deal.Rounds) (full : Full512 d) (R : ∀ (n : Nat), Run N s d n p) (m j : Nat) (b t : Sys.State) (S : Sys.Start b) (T : Stands b t (p m)) (f8 : phase t = 8) (ej : n8 t.mem (CEL + 112) = j) :
    ∃ (e : Nat), (m < e) ∧ (let d' := n8 t.mem (CEL + 72) % 4294967296; Served (Failed p m e) (Gone p d' m e) (Full src comp (p e)) b d' j t (p e)) := by
  have f : Sys.running (phase t) := .inl f8
  have r0 := T.same.2.2
  have low := (A.one_lap R S T f).2.1
  have hj : j ≤ 3 := by rw [← ej]; exact (cells S r0).2.1
  rw [Nat.mod_eq_of_lt (show n8 t.mem (CEL + 72) < 4294967296 by omega)]; dsimp only
  obtain ⟨k21, k18, n2, n8', n18⟩ : (Sys.kept t.mem j 21 % 4 = 3) ∧ (Sys.kept t.mem j 18 < 256) ∧ (Sys.kept t.mem j 18 ≠ 2) ∧ (Sys.kept t.mem j 18 ≠ 8) ∧ (Sys.kept t.mem j 18 ≠ 18) := by obtain ⟨c, H, _⟩ := id T; have := A.came H f8; rw [ej] at this; exact this
  have bad : ∀ {e m1 D : Nat}, D = n8 t.mem (CEL + 72) → m ≤ m1 → m < e → Bytes.Stopped (p e) ∧ (Gone p D m1 e ∨ Full src comp (p e)) → ∃ (e : Nat), (m < e) ∧ (Served (Failed p m e) (Gone p (n8 t.mem (CEL + 72)) m e) (Full src comp (p e)) b (n8 t.mem (CEL + 72)) j t (p e)) := fun {e m1 D} eD l1 l h => by
    subst eD; exact ⟨e, l, h.2.elim (fun g => .gone (gone_from l1 g) h.1) fun g => .full g h.1⟩
  have len : ∀ {t1 : Sys.State} {m1 : Nat}, Stands b t1 (p m1) → ∀ (e : Nat), (t1.disk (n8 t1.mem (CEL + 72) % 4294967296) e).length = 512 := fun {t1 m1} T1 e => by rw [T1.same.2.1]; exact A.blocks R full m1 _ e
  by_cases c15 : Sys.kept t.mem j 18 = 15
  · obtain ⟨e, l, ⟨v, E1, h⟩ | h⟩ := A.goes_on R S T f (by omega) (DR.on b t j S r0 ej (.inl ⟨f8, k21, c15⟩))
    · exact ⟨e, l, .on v (by omega) (.inr c15) E1 h⟩
    · exact bad rfl (Nat.le_refl m) l h
  by_cases c32 : Sys.kept t.mem j 18 < 32
  · have fa : Fault (Sys.kept t.mem j 18) := ⟨c32, c15, n2, n8', n18⟩
    by_cases z : j = 0
    · obtain ⟨e, l, h | h⟩ := A.over DR R S T f (DR.over b t j S r0 ej (.inl ⟨z, .inr ⟨f8, k21, fa⟩⟩))
      · exact ⟨e, l, .finished z (.inr fa) h.1 h.2⟩
      · exact bad rfl (Nat.le_refl m) l h
    · obtain ⟨e, l, ⟨v, E1, h1, h2, h3, h4⟩ | h⟩ := A.goes_on R S T f (by omega) (DR.ended b t j S r0 ej (by omega) k21 (.inr ⟨f8, fa⟩))
      · exact ⟨e, l, .ended v (by omega) (.inr fa) E1 h1 h2 h3 h4⟩
      · exact bad rfl (Nat.le_refl m) l h
  by_cases late : Late t.mem j
  · obtain ⟨e, l, h | h⟩ := A.over DR R S T f (DR.over b t j S r0 ej (.inr (.inl ⟨f8, k21, by omega, late⟩)))
    · exact ⟨e, l, .late (by omega) late h.1 h.2⟩
    · exact bad rfl (Nat.le_refl m) l h
  by_cases now : Sys.kept t.mem j 18 = 128 ∧ ¬ Due t.mem j
  · obtain ⟨e, l, h⟩ := A.answer DR R S r0 (Nat.le_refl m) T hj ⟨fun _ _ => rfl, rfl⟩ ⟨S, r0, ej, now.1, k21, len T, .inl ⟨f8, late, now.2⟩⟩ now.1 f
    exact ⟨e, l, h⟩
  -- `sys` looks for a key first
  obtain ⟨g1, g2⟩ := DR.look b t j S r0 f8 ej k21 (by omega) late fun h => Classical.not_not.1 fun x => now ⟨h, x⟩
  obtain ⟨e1, l1, ⟨t1, r1, T1, _⟩ | h⟩ := A.next_round R S T f g1
  · obtain ⟨p1, Q⟩ := g2 _ r1
    have D1 := nine S r0 f r1
    have f1 : Sys.running (phase t1) := by rw [p1]; split <;> exact running_of (by omega)
    have ph : phase t1 = 11 ∨ phase t1 = 12 := by rw [p1]; split <;> omega
    have e1j : n8 t1.mem (CEL + 112) = j := (Sys.n8_same fun i a b => Q.mem i (.inr (.inl ⟨a, b⟩))).trans ej
    by_cases c3 : n8 t1.mem (CEL + 16) = 3
    · obtain ⟨e, l, h | h⟩ := A.over DR R S T1 f1 (DR.over b t1 j S T1.same.2.2 e1j (.inr (.inr ⟨ph, c3⟩)))
      · exact ⟨e, by omega, .key t1 (by omega) T1.same.2.2 ph c3 Q.disk h.1 (h.2.trans Q.disk)⟩
      · rw [D1] at h; exact bad rfl l1 (by omega) h
    by_cases c128 : Sys.kept t.mem j 18 = 128
    · rw [if_pos c128] at p1
      obtain ⟨e, l, h⟩ := A.answer DR R S r0 l1 T1 hj Q ⟨S, T1.same.2.2, e1j, (kept_quiet Q hj (by decide)).trans c128, by rw [kept_quiet Q hj (by decide)]; exact k21, len T1, .inr ⟨p1, c3⟩⟩ c128 f1
      rw [D1] at h; exact ⟨e, by omega, h⟩
    · rw [if_neg c128] at p1
      obtain ⟨e, l, ⟨v, E1, h⟩ | h⟩ := A.goes_on R S T1 f1 (by omega) (DR.on b t1 j S T1.same.2.2 e1j (.inr ⟨p1, c3⟩))
      · exact ⟨e, by omega, .on v c128 (.inl (by omega)) E1 (quiet_trans Q h)⟩
      · rw [D1] at h; exact bad rfl l1 (by omega) h
  · refine bad rfl (Nat.le_refl m) ?_ h
    rcases Nat.lt_or_eq_of_le l1 with l | l
    · exact l
    · subst l; obtain ⟨c, _, I⟩ := T; exact (not_both h.1 I).elim
end
end Sand.Bytes
