-- SPDX-License-Identifier: GPL-2.0-only
import March
import Typed
import Enter
/-! # Two machines: what a program can learn from the base
Two machines stand at the same instruction, with the same registers and the same memory (that of `sys`, of the processes, and of the base). A command runs with the rights `K`. Their disks may differ in every block that `K` does not allow to read. `machine_blind`: after each record, up to the prompt or a stop, they are at the same instruction again with the same registers and the same memory; so nothing that a program ever sees depends on such a block.
**What is assumed** stands in `Pair`: how two machines go on side by side. The code of the base and nano's programs do the same if registers and memory are the same: that is how a processor works. A call of the firmware is the same question in both. Then the answer is the same, too: the registers and all bytes of our memory after it, also what a failed read leaves in the buffer, which key it is, and whether the disk reports an error. This is assumed only if, for a read, the block that is asked for is the same on both disks: that this is so must be proved at each call. After a write each block that was the same on both disks still is. For ring 3 (`ring`), the memory after it is the same: that is nano's `box_blind`, see code/Ring3.lean.
So these are not covered: firmware whose answer to one question depends on another block than the one that was asked for, for example on what lies in a cache of its own; and time. -/
set_option autoImplicit false
namespace Sand
open Base Asm
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [F : Firm]
/-- **two machines side by side**, at `l` with `c`, the one with the disks `d`, the other with `e`; the rules are those of `Flows` -/
inductive Pair (T : Disks → Disks → List Ins → Cpu → Prop) : Disks → Disks → List Ins → Cpu → Prop
  | now {d e l c} : T d e l c → Pair T d e l c
  | code {U : List Ins → Cpu → Prop} {d e l c} : Leads U l c → (∀ (l : List Ins) (c : Cpu), U l c → Pair T d e l c) → Pair T d e l c
  /-- the same question; a block that is asked for is the same in both; so the answer `c'` is the same -/
  | call {d e l c n} : c.reg 14 = F.gate → c.reg 15 = place n → isPlace n → Asks (fun i q => d i q = e i q) (fun _ _ => True) c →
      (∀ (d' e' : Disks) (c' : Cpu), Reply d c d' c' → Reply e c e' c' → (∀ (i q : Nat), d i q = e i q → d' i q = e' i q) → Pair T d' e' (behind n) c') → Pair T d e (.jr 14 :: l) c
  | far {d e l c b n s} : F.boss.toNat + 0xA000 ≤ c.addr b n → c.addr b n + 8 ≤ F.boss.toNat + 0x21000 → Pair T d e l { c with cmp := none } → Pair T d e (.st b n s :: l) c
  | ring {d e l c n} (a b : Nat) : c.reg 14 = F.boss → c.reg 15 = place n → isPlace n → c.reg 1 = UInt64.ofNat (Code.W + a) → c.reg 2 = UInt64.ofNat (Code.W + b) + F.add → a + 1024 ≤ Code.OWN → b + 16384 ≤ Code.OWN → (∀ (c' : Cpu) (m9 : Sys.Mem), Back a b c c' m9 → Pair T d e (behind n) c') → Pair T d e (.jr 14 :: l) c
theorem Pair.mono {T T' : Disks → Disks → List Ins → Cpu → Prop} {d e : Disks} {l : List Ins} {c : Cpu} (h : Pair T d e l c) (w : ∀ (d e : Disks) (l : List Ins) (c : Cpu), T d e l c → T' d e l c) : Pair T' d e l c := by
  induction h with
  | now h => exact .now (w _ _ _ _ h)
  | code L _ ih => exact .code L ih
  | call g g' p a _ ih => exact .call g g' p a ih
  | far h1 h2 _ ih => exact .far h1 h2 ih
  | ring a b h1 h2 h3 h4 h5 h6 h7 _ ih => exact .ring a b h1 h2 h3 h4 h5 h6 h7 ih
/-- **what one machine does, two do side by side**, if all that may be read is the same on both disks -/
theorem Flows.pair [S : Scope] {T : Disks → List Ins → Cpu → Prop} {d : Disks} {l : List Ins} {c : Cpu} (h : Flows T d l c) :
    ∀ (e : Disks), (∀ (i q : Nat), S.may i q → d i q = e i q) → Pair (fun d' e' l' c' => (T d' l' c') ∧ (∀ (i q : Nat), d i q = e i q → d' i q = e' i q)) d e l c := by
  induction h with
  | now h => exact fun e _ => .now ⟨h, fun _ _ q => q⟩
  | code L _ ih => exact fun e s => .code L fun l c u => ih l c u e s
  | call g14 g15 p a _ ih =>
    intro e s; refine .call g14 g15 p ?_ fun d' e' c' R _ k => ?_
    · cases a with
      | read i q h1 h2 h3 => exact .read i q h1 h2 (s _ _ h3)
      | write i q h1 h2 _ => exact .write i q h1 h2 trivial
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
    · refine Pair.mono (ih d' c' R e' fun i q m => k i q (s i q m)) fun d1 e1 l1 c1 h => ⟨h.1, fun i q m => h.2 i q (k i q m)⟩
  | far h1 h2 _ ih => exact fun e s => .far h1 h2 (ih e s)
  | ring a b h1 h2 h3 h4 h5 h6 h7 _ _ ih => exact fun e s => .ring a b h1 h2 h3 h4 h5 h6 h7 fun c' m9 k => ih c' m9 k e s
/-- the record that stands at some place in an output is one of its records -/
theorem at_record {l : List Sys.Rec} {o r : List UInt8} (h : l.flatMap Sys.enc = o ++ r) (q : o.length % 16 = 0) (l16 : 16 ≤ r.length) : ∃ x ∈ l, r.take 16 = Sys.enc x := by
  have n := congrArg List.length h; rw [Sys.records_length, List.length_append] at n
  have lt : o.length / 16 < l.length := by omega
  have e : l.flatMap Sys.enc = (l.take (o.length / 16)).flatMap Sys.enc ++ (l.drop (o.length / 16)).flatMap Sys.enc := by rw [← List.flatMap_append, List.take_append_drop]
  have e2 := (List.append_inj (h.symm.trans e) (by rw [Sys.records_length, List.length_take]; omega)).2
  rw [List.drop_eq_getElem_cons lt, List.flatMap_cons] at e2
  exact ⟨_, List.getElem_mem lt, by rw [e2, List.take_append_of_le_length (by rw [Sys.enc_length]; omega), List.take_of_length_le (by rw [Sys.enc_length]; omega)]⟩
section
variable {E : Sys.Mem → Prop} {L K : Sandbox.Rights} {D : Nat → Nat → List UInt8} {o' : Nat} {s t : Sys.State} {d e : Disks} {c : Cpu}
/-- **while a command runs with the rights `K`, the base is told to read only blocks of our disk that `K` allows** -/
theorem reads_typed (R : Sys.Runs E L K D o' t) (f : Sys.running (Sys.phase t)) {o r : List UInt8} {p : Nat} (H : Head s d c t o r p) (l16 : 16 ≤ r.length) (k : nat4 r 12 = 4 ∨ nat4 r 12 = 15) :
    (nat4 r 0 = o' % 4294967296) ∧ (Sandbox.may K.read (nat4 r 4 + 4294967296 * nat4 r 8)) := by
  obtain ⟨h14, _, w⟩ := Sys.seen R f; have G := R.1
  have c4 : (Sys.g t.next 4).toNat = Sys.n8 t.mem (Sys.CEL + 32) := Sys.cell G 4 (by decide)
  obtain ⟨l, el, hl⟩ := Sys.run_tame (K := K) (x := t.next) h14 (by rw [c4]; exact f) (fun n n' => (w (by rw [← c4]; exact n) (by rw [← c4]; exact n')).2.2)
  obtain ⟨⟨k', a, b, n⟩, hq, er⟩ := at_record (el.symm.trans H.whole) H.even l16
  obtain ⟨lt, fit, _⟩ := hl _ hq; dsimp only at lt fit
  obtain ⟨e3, e0, e1, e2⟩ := Sys.field_enc k' a b n; rw [← er] at e0 e1 e2 e3
  rw [field_nat r 3 (by decide)] at e3; rw [field_nat r 0 (by decide)] at e0; rw [field_nat r 1 (by decide)] at e1; rw [field_nat r 2 (by decide)] at e2; simp only [Nat.reduceMul] at e0 e1 e2 e3
  have k4 : k' = 4 ∨ k' = 15 := k.imp (fun k => UInt64.toNat_inj.1 (by show k'.toNat = 4; omega)) (fun k => UInt64.toNat_inj.1 (by show k'.toNat = 15; omega))
  obtain ⟨f1, f2, f3⟩ := fit k4
  have g9 : (Sys.g t.next 9).toNat = o' := (Sys.cell G 9 (by decide)).trans G.inv.ours
  have eb : nat4 r 4 + 4294967296 * nat4 r 8 = b.toNat := by
    rw [show nat4 r 4 = _ from e1, show nat4 r 8 = _ from e2, f2, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := b.toNat_lt; omega
  exact ⟨by rw [show nat4 r 0 = _ from e0, f1, g9], by rw [eb]; exact f3⟩
/-- the same in both: each block of disk `i` that `K` allows to read -/
def Agree (K : Sandbox.Rights) (i : Nat) (d e : Disks) : Prop := ∀ (q : Nat), Sandbox.may K.read q → d (i % 4294967296) q = e (i % 4294967296) q
/-- after each of the next `n` records, up to the prompt or a stop: both machines stand at the same instruction with the same registers and the same memory (that is what `Pair` says of `l` and `c`), and the blocks that `K` allows to read are still the same -/
def Kin [Progs] [Firm] (s : Sys.State) (K : Sandbox.Rights) (i : Nat) : Nat → Disks → Disks → List Ins → Cpu → Prop
  | 0, d, e, _, _ => Agree K i d e
  | n + 1, d, e, l, c => (Agree K i d e) ∧ (Pair (fun d' e' l' c' => ((Over l' c') ∧ (Agree K i d' e')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ (((Agree K i d' e') ∧ (Prompt s d' c')) ∨ (Kin s K i n d' e' l' c')))) d e l c)
theorem kin_part (b : Sys.Start s) (box : Boxed F) (hE : ∀ (m : Sys.Mem), E m → ∀ (j : Nat), j < 4 → Sys.Right m j) (n : Nat) :
    ∀ (d e : Disks) (c : Cpu) (t : Sys.State) (o r : List UInt8) (p : Nat), Sys.Runs E L K D o' t → Sys.running (Sys.phase t) → Head s d c t o r p → Agree K o' d e → Kin s K o' n d e (behind Code.loop) c := by
  induction n with
  | zero => intro d e c t o r p _ _ _ a; exact a
  | succ n ih =>
    intro d e c t o r p R f H a; refine ⟨a, ?_⟩
    letI S : Scope := ⟨fun i q => (i = o' % 4294967296) ∧ (Sandbox.may K.read q), fun _ _ => True, fun _ _ _ => True⟩
    have F1 := step (S := S) b box H (fun k => reads_typed R f H (by
      rcases Nat.lt_or_ge r.length 16 with lt | ge
      · have := H.even'; have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; rcases k with k | k <;> exact absurd k (by decide)
      · exact ge) k) (fun _ => trivial) fun _ _ _ _ => trivial
    refine (F1.pair e fun i q m => by rw [m.1]; exact a q m.2).mono ?_
    rintro d' e' l c' ⟨h, k⟩; have a' : Agree K o' d' e' := fun q m => k _ q (a q m)
    rcases h with ⟨h, _⟩ | ⟨rfl, u, o2, r2, p2, H', v⟩
    · exact .inl ⟨h, a'⟩
    · refine .inr ⟨rfl, H.later b ⟨u, o2, r2, p2, H', v⟩, ?_⟩; rcases v with ⟨rfl, _⟩ | ⟨_, x, rfl, rfl, rfl⟩
      · exact .inr (ih _ _ _ _ _ _ _ R f H' a')
      · have R' := Sys.runs_on hE R f u x
        rcases R'.2 with g | g
        · exact .inl ⟨a', u, H', Sys.round_waits b H.rounds (.inl (by unfold Sys.running at f; omega)) x g.1⟩
        · exact .inr (ih _ _ _ _ _ _ _ R' g.1 H' a')
end
/-- **Nothing that a program learns from the base depends on a block that it may not read.** `s`: `sys` has started. In state `t` (17) the typed rights are given; `u`: a round of the same command, in which a program runs. The machine is anywhere in it, between two records. A second one has the same registers and the same memory, and its disks `e` are the same in the blocks of our disk that the typed rights allow to read; all other blocks may differ. Then for any number of records, up to the prompt or a stop: after each one both are at the same instruction, with the same registers and the same memory, and those blocks are the same -/
theorem machine_blind {s t u : Sys.State} {d e : Disks} {c : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (rt : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) (run : Sys.running (Sys.phase u)) (H : Head s d c u o r p)
    (a : Agree (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) d e) (n : Nat) : Kin s (Sys.typed t.next) (Sys.n8 t.mem (Sys.CEL + 72)) n d e (behind Code.loop) c := by
  have f' : Sys.n8 t.mem (Sys.CEL + 32) = 17 := f
  obtain ⟨i, L, G⟩ := Sys.started b rt (by rw [f']; unfold Sys.starting; decide)
  have hE : ∀ (m : Sys.Mem), Sys.EL s.mem s.disk (Sys.n8 s.mem 0x1300010) (Sys.n8 s.mem 0x1300018) (Sys.Real s) i m → ∀ (j : Nat), j < 4 → Sys.Right m j := fun m h => Sys.right_of (D := s.disk) (d := i) b.2.2.2 rfl b.2.2.1 m h.1
  rw [G.inv.ours] at a ⊢
  rcases (Sys.stands hE G f' h).1 with rfl | ⟨_, l⟩ | R
  · exact absurd run (by rw [f]; unfold Sys.running; decide)
  · exfalso; unfold Sys.running Sys.phase at run; rcases l with l | ⟨l, _⟩
    · omega
    · unfold Sys.finding at l; omega
  · exact kin_part b box hE n _ _ _ _ _ _ _ R run H a
end Sand
