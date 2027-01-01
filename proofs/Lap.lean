-- SPDX-License-Identifier: GPL-2.0-only
import Blame
import Heeds
import Hears
/-! # One round of `sys`, as the machine does it
`lap`: a command runs, and a round of `sys` begins. The machine does record after record, until a process is about to go on, or the round is over, or it has stopped, and then for one of the three reasons (`Why`). What the records did is `Heeds`. -/
set_option autoImplicit false
namespace Sand
open Asm Base
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-- the base stands before the jump into around.S: process `j` is about to go on -/
def AtRing (j : Nat) (l : List Ins) (c : Cpu) : Prop := (l = .jr 14 :: (.lab 224 :: behind 224)) ∧ (c.reg 14 = F.boss) ∧ (c.reg 15 = place 224) ∧ (c.reg 1 = UInt64.ofNat (Code.W + Sys.PRC j)) ∧ (c.reg 2 = UInt64.ofNat (Code.W + Sys.TAB j) + F.add)
/-- record 9, up to that jump -/
theorem to_ring {r : List UInt8} {p j : Nat} {c : Cpu} (A : At r p c) (H : Home c.mem) (l16 : 16 ≤ r.length) (k : nat4 r 12 = 9) (hj : j < 4) (ea : nat4 r 0 = Sys.PRC j) (eb : nat4 r 4 = Sys.TAB j) : Leads (fun l c' => (AtRing j l c') ∧ (Poised r p c.mem l c')) (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  have ow : Code.OWN = 33554432 := rfl
  refine reads A (fun sh _ _ => by omega) fun c1 _ g => picks 9 Code.enter (g.k.trans k) (by decide +kernel) _ small rfl fun z => ?_
  refine (poise_ok (r := r) (p := p) (m := c.mem) (c := { c1 with cmp := z }) ⟨g.at'.move fun _ _ => rfl, g.mem, g.own, g.a, g.b, g.n, g.k, g.next, g.base, g.here, g.keep⟩ (H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)) (by rw [ea, ow]; unfold Sys.PRC; omega) (by rw [eb, ow]; unfold Sys.TAB; omega)).mono fun l c' q => ⟨?_, q⟩
  obtain ⟨_, _, _, h1, h2, h3, h4, h5, _⟩ := q; rw [ea] at h4; rw [eb] at h5; exact ⟨h1, h2, h3, h4, h5⟩
/-- what comes of a round that began in `t`; `o0`: the records up to the state `u`, from which on they are counted here -/
inductive Comes [Z : Hist] (L : Prop) (D : Nat) (s t : Sys.State) (o0 : List UInt8) (u : Sys.State) (d' : Disks) (l' : List Ins) (c' : Cpu) : Prop
  /-- process `j` is about to go on; `o`: the records before that; `c0`: how the machine stood when it came to record 9 -/
  | ring (j : Nat) (o r : List UInt8) (l : List Files.Order) (p : Nat) (c0 : Cpu) : j < 4 → AtRing j l' c' → Sys.m t.next = (o0 ++ o) ++ r → (o0 ++ o).length % 16 = 0 → (nat4 r 12 = 9 ∧ nat4 r 0 = Sys.PRC j ∧ nat4 r 4 = Sys.TAB j) → Sys.Heeds Z.sick D o u ⟨view c'.mem, d', t.next⟩ l →
      Head s d' c0 t (o0 ++ o) r p → Poised r p c0.mem l' c' → Comes L D s t o0 u d' l' c'
  /-- the round is over, and no process ran in it -/
  | turn (y o : List UInt8) (l : List Files.Order) : l' = behind Code.loop → Sys.Round t ⟨view c'.mem, d', y⟩ → Sys.m t.next = o0 ++ o → Sys.Heeds Z.sick D o u ⟨view c'.mem, d', y⟩ l → Sys.Hears Z.press Z.key Z.rest o u ⟨view c'.mem, d', y⟩ → Turn s ⟨view c'.mem, d', y⟩ d' c' → Comes L D s t o0 u d' l' c'
  /-- .. or the machine has stopped in the middle of it -/
  | stop (m : Sys.Mem) (x : List UInt8) : Over l' c' → Why L D c'.mem → Sys.Part t ⟨m, d', x⟩ → Comes L D s t o0 u d' l' c'
theorem Hist.le_refl (Z : Hist) : Z.le Z := ⟨id, fun _ => id, fun _ => id, fun _ => id, id⟩
theorem Hist.le.trans {Z Z' Z2 : Hist} (a : Z.le Z') (b : Z'.le Z2) : Z.le Z2 := ⟨fun h => b.1 (a.1 h), fun i h => b.2.1 i (a.2.1 i h), fun k h => b.2.2.1 k (a.2.2.1 k h), fun k h => b.2.2.2.1 k (a.2.2.2.1 k h), fun h => b.2.2.2.2 (a.2.2.2.2 h)⟩
/-- first `T`, and from there on `T'` -/
theorem Flow.bind [S : Scope] {T T' : [Hist] → Disks → List Ins → Cpu → Prop} [Z : Hist] {d : Disks} {l : List Ins} {c : Cpu} (h : Flow T d l c) : (∀ (Z' : Hist), Z.le Z' → ∀ (d : Disks) (l : List Ins) (c : Cpu), T d l c → Flow T' d l c) → Flow T' d l c := by
  induction h with
  | now h => exact fun w => w _ (Hist.le_refl _) _ _ _ h
  | code L _ ih => exact fun w => .code L fun l c u => ih l c u w
  | call a b c d e _ ih => exact fun w => .call a b c d e fun Z' le d' c' R => ih Z' le d' c' R fun Z2 le2 => w Z2 (le.trans le2)
  | far a b _ ih => exact fun w => .far a b (ih w)
  | ring a b e1 e2 e3 e4 e5 e6 e7 e8 _ ih => exact fun w => .ring a b e1 e2 e3 e4 e5 e6 e7 e8 fun c' m9 B => ih c' m9 B w
theorem cell_ld (m : Mem) (a : Nat) : Sys.n8 (view m) a = (ld8 m (Code.W + a)).toNat := by
  unfold view; generalize Code.W = W0
  have l : ∀ (b : Nat), slice m b 8 = [m b, m (b + 1), m (b + 2), m (b + 3), m (b + 4), m (b + 5), m (b + 6), m (b + 7)] := fun b => rfl
  have b0 := (m (W0 + a)).toNat_lt; have b1 := (m (W0 + a + 1)).toNat_lt; have b2 := (m (W0 + a + 2)).toNat_lt; have b3 := (m (W0 + a + 3)).toNat_lt; have b4 := (m (W0 + a + 4)).toNat_lt; have b5 := (m (W0 + a + 5)).toNat_lt; have b6 := (m (W0 + a + 6)).toNat_lt; have b7 := (m (W0 + a + 7)).toNat_lt
  unfold ld8; rw [l, UInt64.toNat_ofNat']; unfold Sys.n8 nat8 nat4; simp only [List.getD_cons_zero, List.getD_cons_succ, ← Nat.add_assoc, Nat.reducePow]; omega
/-- each output ends with the order to run `sys` again, if the machine is not to stop -/
theorem last_run {b t : Sys.State} (B : Sys.Start b) (r : Sys.Rounds b t) : (∃ (q : List UInt8) (n : UInt64), Sys.m t.next = q ++ Sys.enc (3, 0, n, 0)) ∨ (∃ (o : List UInt8), Sys.m t.next = o ++ Sys.enc (7, 0, 0, 0)) := by
  have nx : ∀ {x o : List UInt8} {f a n : UInt64}, ∃ (q : List UInt8) (n' : UInt64), Sys.nxt x f a n o = q ++ Sys.enc (3, 0, n', 0) := fun {x o f a n} => ⟨_, 512 + n, by unfold Sys.nxt Sys.run; rw [Sys.rcd_eq]⟩
  have pr : ∀ {x o : List UInt8}, ∃ (q : List UInt8) (n' : UInt64), Sys.prompt x o = q ++ Sys.enc (3, 0, n', 0) := fun {x o} => by delta Sys.prompt; exact nx
  have ha : ∀ {x o : List UInt8}, ∃ (q : List UInt8), Sys.halt x o = q ++ Sys.enc (7, 0, 0, 0) := fun {x o} => ⟨o, by unfold Sys.halt; rw [Sys.rcd_eq]⟩
  obtain ⟨l1, l4, _⟩ := Sys.Keyed.long B r
  rcases Classical.em (Sys.phase t = 3) with f | f
  · rw [Sys.m_3 (l4.trans f)]; unfold Sys.key; dsimp only; repeat' split
    all_goals first | with_reducible exact .inl nx | with_reducible exact .inl pr | with_reducible exact .inr ha
  · rcases Sys.Keyed.m_ends l1 (.inl (by rw [l4]; exact f)) with ⟨o, e⟩ | ⟨f', a, n, o, _, _, _, e⟩ | ⟨o, e⟩
    · rw [e]; exact .inl pr
    · rw [e]; exact .inl nx
    · rw [e]; exact .inr ha
/-- a record that is not the last one of an output that `Sized` allows -/
theorem not_last {L : Prop} {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (h : Head s d c t o r p) (l16 : 16 ≤ r.length) (sz : Sys.Takes.Sized L t.next 1 r) (n : ¬ (nat4 r 12 = 3 ∧ nat4 r 0 = 0)) : r.drop 16 ≠ [] := by
  intro z
  have er : r.take 16 = r := List.take_of_length_le (List.drop_eq_nil_iff.1 z)
  have lr : r.length = 16 := by have := List.drop_eq_nil_iff.1 z; omega
  have same : ∀ {q : List UInt8} {x : Sys.Rec}, Sys.m t.next = q ++ Sys.enc x → r.take 16 = Sys.enc x := fun {q x} e => by
    rw [er]; exact (List.append_inj' (h.whole.symm.trans e) (by rw [lr, Sys.enc_length])).2
  rcases last_run b h.rounds with ⟨q, k, e⟩ | ⟨q, e⟩
  · obtain ⟨a0, _, _, a3⟩ := nat4_enc (same e); exact n ⟨a3, a0⟩
  · obtain ⟨_, _, _, a3⟩ := nat4_enc (same e)
    obtain ⟨l, e1, e2, _⟩ := sz
    obtain ⟨x, m, ex⟩ := record_at l [] r e1.symm rfl (fun e => by rw [e] at lr; cases lr)
    obtain ⟨_, _, _, b3⟩ := nat4_enc ex; obtain ⟨⟨_, k2, k3, _, _⟩, _⟩ := e2 x m
    rw [a3] at b3; exact k3 (UInt64.toNat_inj.1 (by simp only [UInt64.reduceToNat, Nat.reduceMod] at b3 ⊢; omega))
/-- what is left of an output that `Sized` allows -/
theorem sized_drop {L : Prop} {x r : List UInt8} {n : Nat} (h : Sys.Takes.Sized L x n r) : Sys.Takes.Sized L x n (r.drop 16) := by
  obtain ⟨l, rfl, h2, h3⟩ := h
  cases l with
  | nil => exact ⟨[], rfl, h2, h3⟩
  | cons y l =>
    refine ⟨l, ?_, fun z m => h2 z (List.mem_cons_of_mem _ m), ?_⟩
    · rw [List.flatMap_cons, List.drop_append_of_le_length (by rw [Sys.enc_length]; omega), List.drop_of_length_le (by rw [Sys.enc_length]; omega), List.nil_append]
    · rw [List.countP_cons] at h3; omega
/-- what one record adds to `Hears` -/
theorem hears_on {t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {Z Z' : Hist} (le : Z.le Z') {u : Sys.State} {m' : Mem} {d' : Disks} {y : List UInt8} (l16 : 16 ≤ r.length) (K : Sys.Hears Z.press Z.key Z.rest o u ⟨view c.mem, d, t.next⟩) (T : Tells (Z := Z') r c.mem d d' m') (g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view m', d', y⟩) :
    Sys.Hears Z'.press Z'.key Z'.rest (o ++ r.take 16) u ⟨view m', d', y⟩ := by
  have f3 := field_nat r 3 (by decide); have f0 := field_nat r 0 (by decide); have f1 := field_nat r 1 (by decide); have f2 := field_nat r 2 (by decide)
  exact .snoc (K.later le.2.2.1 le.2.2.2.1 le.2.2.2.2) (by rw [List.length_take]; omega) (by rw [f0, f1, f2, f3]; exact g) (fun e => T.2.2.2.2.1 (by rw [f3] at e; exact e)) (fun e => T.2.2.2.2.2.1 (by rw [f3] at e; exact e)) fun e n => T.2.2.2.2.2.2 (by rw [f3] at e; exact e) (by rw [f0] at n; exact n)
/-- **one round while a command runs**: `r`, what is still to be done of it, has only records that the base takes -/
theorem lap {L : Prop} {s t u : Sys.State} {o0 : List UInt8} {D : Nat} (b : Sys.Start s) (box : Boxed F) (our : (Sys.g t.next 9).toNat = D) (few : D < F.disks) (wh : F.whole D) :
    ∀ (n : Nat) [Z : Hist] {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} {l : List Files.Order}, r.length ≤ 16 * n → r ≠ [] → Sys.Takes.Sized L t.next 1 r → Head s d c t (o0 ++ o) r p → Sys.Heeds Z.sick D o u ⟨view c.mem, d, t.next⟩ l → Sys.Hears Z.press Z.key Z.rest o u ⟨view c.mem, d, t.next⟩ → Flow (Comes L D s t o0 u) d (behind Code.loop) c := by
  intro n; induction n with
  | zero => intro _ d c o r p l h ne _ _ _ _; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) ne
  | succ n ih =>
    intro Z d c o r p l hn ne sz H K K2
    have l16 : 16 ≤ r.length := by have := H.even'; have := List.length_pos_iff.2 ne; omega
    obtain ⟨xs, e1, e2, _⟩ := id sz
    obtain ⟨x, m, ex⟩ := record_at xs [] r e1.symm rfl ne
    obtain ⟨a0, a1, a2, a3⟩ := nat4_enc ex
    obtain ⟨⟨_, k2, _, _, _⟩, _⟩ := e2 x m
    have k : nat4 r 12 = x.1.toNat := by rw [a3]; omega
    by_cases k9 : nat4 r 12 = 9
    · obtain ⟨j, hj, ea, eb, _⟩ := (H.orders b l16).2.2.2 k9
      exact .code (to_ring H.at' H.home l16 k9 hj ea eb) fun l' c' q => .now (.ring j o r l p c hj q.1 H.whole H.even ⟨k9, ea, eb⟩ (by rw [q.2.view]; exact K) H q.2)
    have n9 : x.1 ≠ 9 := fun e => k9 (by rw [k, e]; rfl)
    -- what the record did, for `Heeds`
    have on : ∀ [Z' : Hist] (le : Z.le Z') {d' : Disks} {c' : Cpu} {y : List UInt8}, Tells r c.mem d d' c'.mem → Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d', y⟩ → ∃ (l' : List Files.Order), Sys.Heeds Z'.sick D (o ++ r.take 16) u ⟨view c'.mem, d', y⟩ l' := fun {Z'} le {d' c' y} T g => by
      obtain ⟨t1, t5, t2, t3, _⟩ := T
      have cell : Sys.n8 (view c'.mem) (Sys.CEL + 24) = (ld8 c'.mem (Code.W + 0x1200018)).toNat := cell_ld _ _
      have q : Sys.Obeys (fun _ _ _ => True) (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d', y⟩ :=
        ⟨g, fun z w => (t2 z (UInt64.toNat_inj.1 (cell.symm.trans w))).trans (by unfold slice Sys.slice view; simp only [Sys.BLK, Nat.add_assoc]), fun _ => trivial, t3⟩
      have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
      have f3 := field_nat r 3 (by decide); have f0 := field_nat r 0 (by decide); have f1 := field_nat r 1 (by decide); have f2 := field_nat r 2 (by decide)
      refine ⟨_, .snoc (K.later le.1) lc (by rw [f3]; exact k9) (by rw [f0, f1, f2, f3]; exact q) (fun z w => t1 (by rw [f3] at z; exact z) fun e => w (cell.trans (by rw [e]; rfl))) fun z => ?_⟩
      rw [f3] at z; unfold Sys.said; dsimp only; rw [cell]; rcases z with z | z | z
      · have g15 := g; rw [z] at g15; simp [Sys.Obey] at g15; rw [← cell]; exact g15.2.2.2.imp (fun e => e.1) fun e => e.1
      · exact (t5 (.inl z)).imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
      · exact (t5 (.inr z)).imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
    refine (tread b box H (fun _ => trivial) (fun _ => trivial) fun _ _ _ _ => trivial).bind ?_
    rintro Z' le d' l' c' (⟨u, rfl, e⟩ | ⟨rfl, _, T, ⟨n3, H', g⟩ | ⟨z, y, g, R, H'⟩⟩)
    · exact .now (.stop _ _ u (blame b H ne sz our few wh H.home.few e) ⟨_, _, H.whole, H.even, H.done⟩)
    · obtain ⟨l2, K'⟩ := on le T g
      exact ih (by rw [List.length_drop]; omega) (not_last b H l16 sz n3) (sized_drop sz) (by rw [← List.append_assoc]; exact H') K' (hears_on le l16 K2 T g)
    · obtain ⟨l2, K'⟩ := on le T g
      refine .now (.turn y (o ++ r.take 16) l2 rfl R ?_ K' (hears_on le l16 K2 T g) H')
      rw [H.whole, ← List.append_assoc]; congr 1; exact (List.take_of_length_le (List.drop_eq_nil_iff.1 z)).symm
end Sand
