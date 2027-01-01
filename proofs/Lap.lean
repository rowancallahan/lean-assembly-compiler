-- SPDX-License-Identifier: GPL-2.0-only
import Blame
import Asking
/-! # One round of `sys`, as the machine does it
`lap`: a command runs, and a round of `sys` begins. The machine does record after record, until a process is about to go on, or the round is over, or it has stopped, and then for one of the three reasons (`Why`). What the records did is `Heeds`. -/
set_option autoImplicit false
namespace Sand
open Asm Base
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-- records, one after the other, and no process runs in them; the orders to disk `D` in them; an error of the disk in them has a reason -/
inductive Heeds [Z : Hist] (D : Nat) : List UInt8 → Sys.State → Sys.State → List Files.Order → Prop where
  | nil (s : Sys.State) : Heeds D [] s s []
  | snoc {o : List UInt8} {x : Sys.Rec} {s t u : Sys.State} {l : List Files.Order} : Heeds D o s t l → x.1 ≠ 9 → Sys.Obeys (fun _ _ _ => True) (Sys.field (Sys.enc x) 0 3) (Sys.field (Sys.enc x) 0 0) (Sys.field (Sys.enc x) 0 1) (Sys.field (Sys.enc x) 0 2) t u →
      ((x.1 = 15 ∨ x.1 = 6) → Sys.n8 u.mem (Sys.CEL + 24) ≠ 0 → Z.sick) →
      Heeds D (o ++ Sys.enc x) s u (l ++ Sys.order D (Sys.field (Sys.enc x) 0 3) (Sys.field (Sys.enc x) 0 0) (Sys.field (Sys.enc x) 0 1) (Sys.field (Sys.enc x) 0 2) t)
theorem Heeds.log [Z : Hist] {D : Nat} {o : List UInt8} {s t : Sys.State} {l : List Files.Order} (h : Heeds D o s t l) : Sys.Log (fun _ _ _ => True) D o s t l := by
  induction h with
  | nil => exact .nil _
  | snoc _ _ q _ ih => exact .snoc ih (Sys.enc_length _) q
/-- what has gone wrong stays so -/
theorem Heeds.later {Z Z' : Hist} (le : Z.le Z') {D : Nat} {o : List UInt8} {s t : Sys.State} {l : List Files.Order} (h : Heeds (Z := Z) D o s t l) : Heeds (Z := Z') D o s t l := by
  induction h with
  | nil => exact .nil _
  | snoc _ n q w ih => exact .snoc ih n q fun a b => le.1 (w a b)
/-- the base stands before the jump into around.S: process `j` is about to go on -/
def AtRing (j : Nat) (l : List Ins) (c : Cpu) : Prop := (l = .jr 14 :: (.lab 224 :: behind 224)) ∧ (c.reg 14 = F.boss) ∧ (c.reg 15 = place 224) ∧ (c.reg 1 = UInt64.ofNat (Code.W + Sys.PRC j)) ∧ (c.reg 2 = UInt64.ofNat (Code.W + Sys.TAB j) + F.add)
/-- record 9, up to that jump -/
theorem to_ring {r : List UInt8} {p j : Nat} {c : Cpu} (A : At r p c) (H : Home c.mem) (l16 : 16 ≤ r.length) (k : nat4 r 12 = 9) (hj : j < 4) (ea : nat4 r 0 = Sys.PRC j) (eb : nat4 r 4 = Sys.TAB j) : Leads (fun l c' => (AtRing j l c') ∧ (view c'.mem = view c.mem)) (behind Code.loop) c := by
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  refine reads A (fun sh _ _ => by omega) fun c1 _ g => picks 9 Code.enter (g.k.trans k) (by decide +kernel) _ small rfl fun z => ?_
  have H1 : Home c1.mem := H.keep fun a ha => g.keep a (by rw [num_DEV] at ha; nums at ha ⊢; omega)
  have ba : c1.reg 11 = 2159017984 := g.base
  have ad := H1.add; have bo := H1.boss; nums at ad bo; have a := g.a; have b := g.b; rw [ea] at a; rw [eb] at b
  have l1 : ¬ (33554432 : UInt64) ≤ c1.reg 8 := fun g => by have := UInt64.le_iff_toNat_le.1 g; rw [a] at this; simp only [UInt64.reduceToNat] at this; unfold Sys.PRC at this; omega
  have l2 : ¬ (33554432 : UInt64) ≤ c1.reg 1 := fun g => by have := UInt64.le_iff_toNat_le.1 g; rw [b] at this; simp only [UInt64.reduceToNat] at this; unfold Sys.TAB at this; omega
  have w : ∀ (x : UInt64) (n : Nat), x.toNat = n → n < 33554432 → x + 2382364672 = UInt64.ofNat (Code.W + n) := fun x n e hn => UInt64.toNat_inj.1 (by nums; rw [UInt64.toNat_add, e, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega)
  have e1 := w _ _ a (by unfold Sys.PRC; omega); have e2 := w _ _ b (by unfold Sys.TAB; omega)
  rw [at_enter]; apply does; unfold enterCode Code.OWN
  have f : ∀ (n : Nat), (2382364672 : UInt64) + UInt64.ofNat n = UInt64.ofNat (Code.W + n) := fun n => by rw [UInt64.ofNat_add]; rfl
  walk [ba, l1, l2, ad, bo, e1, e2]; refine .now ⟨⟨rfl, rfl, rfl, f _, congrArg (· + F.add) (f _)⟩, ?_⟩
  rw [← g.mem]; funext i; exact write_off _ _ _ _ (by rw [word_len]; nums; omega)
/-- what comes of a round that began in `t` -/
inductive Comes [Z : Hist] (L : Prop) (D : Nat) (s t : Sys.State) (d' : Disks) (l' : List Ins) (c' : Cpu) : Prop
  /-- process `j` is about to go on; `o`: the records before that -/
  | ring (j : Nat) (o r : List UInt8) (l : List Files.Order) : j < 4 → AtRing j l' c' → Sys.m t.next = o ++ r → o.length % 16 = 0 → (nat4 r 12 = 9 ∧ nat4 r 0 = Sys.PRC j ∧ nat4 r 4 = Sys.TAB j) → Heeds D o t ⟨view c'.mem, d', t.next⟩ l → Comes L D s t d' l' c'
  /-- the round is over, and no process ran in it -/
  | turn (y : List UInt8) (l : List Files.Order) : l' = behind Code.loop → Sys.Round t ⟨view c'.mem, d', y⟩ → Heeds D (Sys.m t.next) t ⟨view c'.mem, d', y⟩ l → Turn s ⟨view c'.mem, d', y⟩ d' c' → Comes L D s t d' l' c'
  | stop : Over l' c' → Why L D c'.mem → Comes L D s t d' l' c'
theorem Hist.le_refl (Z : Hist) : Z.le Z := ⟨id, fun _ => id⟩
theorem Hist.le.trans {Z Z' Z2 : Hist} (a : Z.le Z') (b : Z'.le Z2) : Z.le Z2 := ⟨fun h => b.1 (a.1 h), fun i h => b.2 i (a.2 i h)⟩
/-- first `T`, and from there on `T'` -/
theorem Flow.bind [S : Scope] {T T' : [Hist] → Disks → List Ins → Cpu → Prop} [Z : Hist] {d : Disks} {l : List Ins} {c : Cpu} (h : Flow T d l c) : (∀ (Z' : Hist), Z.le Z' → ∀ (d : Disks) (l : List Ins) (c : Cpu), T d l c → Flow T' d l c) → Flow T' d l c := by
  induction h with
  | now h => exact fun w => w _ (Hist.le_refl _) _ _ _ h
  | code L _ ih => exact fun w => .code L fun l c u => ih l c u w
  | call a b c d _ ih => exact fun w => .call a b c d fun Z' le d' c' R => ih Z' le d' c' R fun Z2 le2 => w Z2 (le.trans le2)
  | far a b _ ih => exact fun w => .far a b (ih w)
  | ring a b e1 e2 e3 e4 e5 e6 e7 _ ih => exact fun w => .ring a b e1 e2 e3 e4 e5 e6 e7 fun c' m9 B => ih c' m9 B w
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
  · rcases Sys.Keyed.m_ends l1 (.inl (by rw [l4]; exact f)) with ⟨o, e⟩ | ⟨f', a, n, o, _, _, e⟩ | ⟨o, e⟩
    · rw [e]; exact .inl pr
    · rw [e]; exact .inl nx
    · rw [e]; exact .inr ha
/-- a record that is not the last one of an output that `Sized` allows -/
theorem not_last {L : Prop} {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (h : Head s d c t o r p) (l16 : 16 ≤ r.length) (sz : Sys.Takes.Sized L t.next 1 (Sys.m t.next)) (n : ¬ (nat4 r 12 = 3 ∧ nat4 r 0 = 0)) : r.drop 16 ≠ [] := by
  intro z
  have er : r.take 16 = r := List.take_of_length_le (List.drop_eq_nil_iff.1 z)
  have lr : r.length = 16 := by have := List.drop_eq_nil_iff.1 z; omega
  have same : ∀ {q : List UInt8} {x : Sys.Rec}, Sys.m t.next = q ++ Sys.enc x → r.take 16 = Sys.enc x := fun {q x} e => by
    rw [er]; exact (List.append_inj' (h.whole.symm.trans e) (by rw [lr, Sys.enc_length])).2
  rcases last_run b h.rounds with ⟨q, k, e⟩ | ⟨q, e⟩
  · obtain ⟨a0, _, _, a3⟩ := nat4_enc (same e); exact n ⟨a3, a0⟩
  · obtain ⟨_, _, _, a3⟩ := nat4_enc (same e)
    obtain ⟨l, e1, e2, _⟩ := sz
    obtain ⟨x, m, ex⟩ := record_at l o r (e1.symm.trans h.whole) h.even (fun e => by rw [e] at lr; cases lr)
    obtain ⟨_, _, _, b3⟩ := nat4_enc ex; obtain ⟨⟨_, k2, k3, _, _⟩, _⟩ := e2 x m
    rw [a3] at b3; exact k3 (UInt64.toNat_inj.1 (by simp only [UInt64.reduceToNat, Nat.reduceMod] at b3 ⊢; omega))
/-- **one round while a command runs** -/
theorem lap {L : Prop} {s t : Sys.State} {D : Nat} (b : Sys.Start s) (box : Boxed F) (sz : Sys.Takes.Sized L t.next 1 (Sys.m t.next)) (our : (Sys.g t.next 9).toNat = D) (few : D < F.disks) (wh : F.whole D) :
    ∀ (n : Nat) [Z : Hist] {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} {l : List Files.Order}, r.length ≤ 16 * n → r ≠ [] → Head s d c t o r p → Heeds D o t ⟨view c.mem, d, t.next⟩ l → Flow (Comes L D s t) d (behind Code.loop) c := by
  intro n; induction n with
  | zero => intro _ d c o r p l h ne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) ne
  | succ n ih =>
    intro Z d c o r p l hn ne H K
    have l16 : 16 ≤ r.length := by have := H.even'; have := List.length_pos_iff.2 ne; omega
    obtain ⟨xs, e1, e2, _⟩ := id sz
    obtain ⟨x, m, ex⟩ := record_at xs o r (e1.symm.trans H.whole) H.even ne
    obtain ⟨a0, a1, a2, a3⟩ := nat4_enc ex
    obtain ⟨⟨_, k2, _, _, _⟩, _⟩ := e2 x m
    have k : nat4 r 12 = x.1.toNat := by rw [a3]; omega
    obtain ⟨f3, f0, f1, f2⟩ := Sys.field_enc x.1 x.2.1 x.2.2.1 x.2.2.2
    by_cases k9 : nat4 r 12 = 9
    · obtain ⟨j, hj, ea, eb, _⟩ := (H.orders b l16).2.2.2 k9
      exact .code (to_ring H.at' H.home l16 k9 hj ea eb) fun l' c' u => .now (.ring j o r l hj u.1 H.whole H.even ⟨k9, ea, eb⟩ (by rw [u.2]; exact K))
    have n9 : x.1 ≠ 9 := fun e => k9 (by rw [k, e]; rfl)
    -- what the record did, for `Heeds`
    have on : ∀ [Z' : Hist] (le : Z.le Z') {d' : Disks} {c' : Cpu} {y : List UInt8}, Tells r c.mem d d' c'.mem → Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d', y⟩ → ∃ (l' : List Files.Order), Heeds D (o ++ r.take 16) t ⟨view c'.mem, d', y⟩ l' := fun {Z'} le {d' c' y} T g => by
      obtain ⟨t1, t2, t3⟩ := T
      have cell : Sys.n8 (view c'.mem) (Sys.CEL + 24) = (ld8 c'.mem (Code.W + 0x1200018)).toNat := cell_ld _ _
      have q : Sys.Obeys (fun _ _ _ => True) (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d', y⟩ :=
        ⟨g, fun z w => (t2 z (UInt64.toNat_inj.1 (cell.symm.trans w))).trans (by unfold slice Sys.slice view; simp only [Sys.BLK, Nat.add_assoc]), fun _ => trivial, t3⟩
      rw [ex]; refine ⟨_, .snoc (K.later le) n9 ?_ fun z w => t1 ?_ fun e => w (cell.trans (by rw [e]; rfl))⟩
      · rw [a0, a1, a2, a3] at q; rw [f0, f1, f2, f3]; exact q
      · rw [k]; exact z.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
    refine (tread b box H (fun _ => trivial) fun _ => trivial).bind ?_
    rintro Z' le d' l' c' (⟨u, _, e⟩ | ⟨rfl, _, T, ⟨n3, H', g⟩ | ⟨z, y, g, R, H'⟩⟩)
    · exact .now (.stop u (blame b H ne sz our few wh H.home.few e))
    · obtain ⟨l2, K'⟩ := on le T g
      exact ih (by rw [List.length_drop]; omega) (not_last b H l16 sz n3) H' K'
    · obtain ⟨l2, K'⟩ := on le T g
      refine .now (.turn y l2 rfl R ?_ H')
      rw [H.whole, show r = r.take 16 from (List.take_of_length_le (List.drop_eq_nil_iff.1 z)).symm]; exact K'
end Sand
