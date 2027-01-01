-- SPDX-License-Identifier: GPL-2.0-only
import Able
/-! # What the firmware of the example answers
To each call one answer, the same for the same state of the processor (and the block that is read): it does what was asked, and says 0. Three answers are not 0: for other protocols than that of the disks (label 128), behind `note` and `begin` (122, 124), where 0 means "lacks something"; and for a key if none was pressed. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top Proven.Top.Alloc X86K Asm JT NanoMain ExprSpec
section
variable [P : Progs] [B : Boots]
/-- a copy to a place in our window, `n` bytes at `a`, from the firmware's memory -/
theorem gate_copies (H : Fair B) (A : Apart B) {s : X86KState} (R : Room s) (z : UInt64) (ns : ¬ Flushing (cpuOf s)) (h0 : (cpuOf s).reg 0 = B.copy) {a n : Nat} (h1 : (cpuOf s).reg 1 = UInt64.ofNat a + B.add) (h8 : (cpuOf s).reg 8 = UInt64.ofNat n) (lo : Code.REC ≤ a) (hi : a + n ≤ LIMIT) (ha : a < LIMIT) :
    ∃ (s' : X86KState), (∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = z) ∧ ((cpuOf s').mem = Base.write (cpuOf s).mem a (B.rd ((cpuOf s).reg 2) n)) := by
  have f : ∀ g ∈ [B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8], ¬ (cpuOf s).reg 0 = g := fun g hg e => H.others g hg (h0.symm.trans e)
  have w1 : ∀ {A : Prop} {i : Nat}, (cpuOf s).reg 0 = (Boots.firm (B := B)).read i → A := fun e => absurd (h0.symm.trans e) (H.read _)
  have w2 : ∀ {A : Prop} {i : Nat}, (cpuOf s).reg 0 = (Boots.firm (B := B)).write i → A := fun e => absurd (h0.symm.trans e) (H.write _)
  have ln : (B.rd ((cpuOf s).reg 2) n).length = n := by simp [Boots.rd]
  have hi' := hi; rw [show LIMIT = 2684354560 from rfl] at hi'; nums at lo
  obtain ⟨s', k1, k2, k3⟩ := window_met R a (B.rd ((cpuOf s).reg 2) n) z (by nums; omega) (by rw [ln]; exact hi)
  have m : (cpuOf s').mem = Base.write (cpuOf s).mem a (B.rd ((cpuOf s).reg 2) n) := k3
  have nb : ∀ {A : Prop} {b : Nat}, b < 0x200000 → (cpuOf s).reg 1 = B.boss + UInt64.ofNat b → A := fun hb e => absurd (h1.symm.trans e) (H.apart a _ ha hb)
  have one : ∀ (x k : Nat), (cpuOf s).reg 1 = UInt64.ofNat x + B.add → (cpuOf s).reg 8 = UInt64.ofNat k → x + k ≤ 2 ^ 63 → (x = a) ∧ (k = n) := fun x k e1 e8 l => ⟨real_one (by omega) (by omega) (e1.symm.trans h1), num_one (by omega) (by omega) (e8.symm.trans h8)⟩
  have off : ∀ (x k : Nat), (cpuOf s).reg 1 = UInt64.ofNat x + B.add → (cpuOf s).reg 8 = UInt64.ofNat k → Sand.Room x k → ∀ (y : Nat), (y < x ∨ x + k ≤ y) → (cpuOf s').mem y = (cpuOf s).mem y := fun x k e1 e8 rm y hy => by
    obtain ⟨rfl, rfl⟩ := one x k e1 e8 (by unfold Sand.Room at rm; nums at rm; omega); rw [m]; unfold Base.write; rw [if_neg (by rw [ln]; omega)]
  refine ⟨s', fun d => ⟨k1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩, k2, m⟩
  · exact fun _ _ _ e => w1 e
  · exact fun _ _ _ e => w2 e
  · exact fun _ e => absurd e (f (B.fn 152) (by simp))
  · exact fun x k _ e1 e8 rm => ⟨rfl, off x k e1 e8 rm⟩
  · exact fun _ _ _ _ e _ _ _ _ _ => nb (by omega) e
  · exact fun e => absurd e (f (B.fn 96) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.keys + 8)) (by simp))
  · exact fun e => absurd e (f (B.fn 248) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.text + 8)) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.text + 40)) (by simp))
  · exact fun n l e1 e2 => absurd ⟨(n, l), e1, e2⟩ ns
  · exact fun n hn e => absurd (h0.symm.trans e) (H.forward n hn)
  · intro _ x k _ e1 e8 _ sx; unfold Shelf at sx; rw [num_DEV] at sx; nums at sx; obtain ⟨rfl, rfl⟩ := one x k e1 e8 (by omega); exact m
  · exact fun x k _ e1 e8 rm => off x k e1 e8 rm
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun _ e => nb (b := 0) (by decide) (e.trans (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun _ _ e => absurd e (f _ (by simp))
  · exact fun _ e => absurd e (f _ (by simp))
/-- an answer does not depend on what the disks hold, but for a block that is read, and a write -/
theorem Gate.other {s s' : X86KState} {d e : Disks} (G : Gate ⟨s, d⟩ ⟨s', d⟩) (rd : ∀ (i : Nat) (q : UInt64), Calls i q (cpuOf s) → (cpuOf s).reg 0 = (Boots.firm (B := B)).read i → (cpuOf s').reg 0 = 0 → d i q.toNat = e i q.toNat) (wr : ∀ (i : Nat), (cpuOf s).reg 0 ≠ (Boots.firm (B := B)).write i) : Gate ⟨s, e⟩ ⟨s', e⟩ := by
  obtain ⟨h0, ⟨h1, _, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _, _, _, _⟩, hg, _⟩ := G
  refine ⟨h0, ⟨fun i q c f => ⟨rfl, (h1 i q c f).2.1, fun z => ?_⟩, fun i _ _ f => absurd f (wr i), fun x a b c => ⟨rfl, (h3 x a b c).2⟩, fun x n a b c f => ⟨rfl, (h4 x n a b c f).2⟩, fun a b n q1 q2 q3 q4 q5 q6 q7 => ⟨rfl, (h5 a b n q1 q2 q3 q4 q5 q6 q7).2⟩, fun a b => ⟨rfl, (h6 a b).2⟩, fun a b c => ⟨rfl, (h7 a b c).2⟩, fun a b => ⟨rfl, (h8 a b).2⟩, fun a b => ⟨rfl, (h9 a b).2⟩, fun a b => ⟨rfl, (h10 a b).2⟩, fun n l a b c => ⟨rfl, (h11 n l a b c).2⟩, fun n a b => ⟨rfl, (h12 n a b).2⟩, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, hg, fun _ => rfl⟩
  have := (h1 i q c f).2.2 z; dsimp only at this ⊢; rw [← rd i q c f z]; exact this
/-- a copy to BOSS, out of the memory of `sys` -/
theorem gate_boss (H : Fair B) {s : X86KState} (R : Room s) (z : UInt64) (ns : ¬ Flushing (cpuOf s)) (h0 : (cpuOf s).reg 0 = B.copy) {a b n : Nat} (h1 : (cpuOf s).reg 1 = B.boss + UInt64.ofNat b) (h2 : (cpuOf s).reg 2 = UInt64.ofNat (Code.W + a) + B.add) (h8 : (cpuOf s).reg 8 = UInt64.ofNat n) (ha : a + n ≤ 0x12000000) (hb : 0x8000 ≤ b) (hc : b + n ≤ 0xA000) :
    ∃ (s' : X86KState), (∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = z) := by
  have f : ∀ g ∈ [B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8], ¬ (cpuOf s).reg 0 = g := fun g hg e => H.others g hg (h0.symm.trans e)
  have w1 : ∀ {A : Prop} {i : Nat}, (cpuOf s).reg 0 = (Boots.firm (B := B)).read i → A := fun e => absurd (h0.symm.trans e) (H.read _)
  have w2 : ∀ {A : Prop} {i : Nat}, (cpuOf s).reg 0 = (Boots.firm (B := B)).write i → A := fun e => absurd (h0.symm.trans e) (H.write _)
  have ln := Base.slice_len (cpuOf s).mem (Code.W + a) n
  obtain ⟨s', k1, k2, k3⟩ := boss_met R b (Base.slice (cpuOf s).mem (Code.W + a) n) z hb (by rw [ln]; exact hc)
  have m : (cpuOf s').mem = Base.write (cpuOf s).mem (Code.W + Sys.BOS + b) (Base.slice (cpuOf s).mem (Code.W + a) n) := k3
  have nw : ∀ {A : Prop} {x : Nat}, x < LIMIT → (cpuOf s).reg 1 = UInt64.ofNat x + B.add → A := fun hx e => absurd (e.symm.trans h1) (H.apart _ b hx (by omega))
  have nr : ∀ {A : Prop} {x k : Nat}, Sand.Room x k → (cpuOf s).reg 1 = UInt64.ofNat x + B.add → A := fun rm e => nw (by unfold Sand.Room at rm; nums at rm ⊢; omega) e
  refine ⟨s', fun d => ⟨k1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩, k2⟩
  · exact fun _ _ _ e => w1 e
  · exact fun _ _ _ e => w2 e
  · exact fun _ e => absurd e (f (B.fn 152) (by simp))
  · exact fun _ _ _ e _ rm => nr rm e
  · intro a' b' n' _ e1 e2 e8 ha' hb' hc'
    obtain rfl := boss_one (by omega) (by omega) (e1.symm.trans h1); obtain rfl := num_one (by omega) (by omega) (e8.symm.trans h8)
    have ea := real_one (by nums; omega) (by nums; omega) (e2.symm.trans h2); obtain rfl : a' = a := by omega
    exact ⟨rfl, fun _ => m⟩
  · exact fun e => absurd e (f (B.fn 96) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.keys + 8)) (by simp))
  · exact fun e => absurd e (f (B.fn 248) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.text + 8)) (by simp))
  · exact fun e => absurd e (f (B.w8 (B.text + 40)) (by simp))
  · exact fun n l e1 e2 => absurd ⟨(n, l), e1, e2⟩ ns
  · exact fun n hn e => absurd (h0.symm.trans e) (H.forward n hn)
  · exact fun _ _ _ _ e _ _ sx => nw (by unfold Shelf at sx; rw [num_DEV] at sx; nums at sx ⊢; omega) e
  · exact fun _ _ _ e _ rm => nr rm e
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · intro _ e; have := boss_one (a := 0) (b := b) (by decide) (by omega) ((by simpa using e.symm : B.boss + UInt64.ofNat 0 = (cpuOf s).reg 1).trans h1); omega
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun e => absurd e (f _ (by simp))
  · exact fun _ _ e => absurd e (f _ (by simp))
  · exact fun _ e => absurd e (f _ (by simp))
/-- an answer that changes nothing: with any number, if it is not 0, or if 0 promises nothing here -/
theorem gate_calm {s : X86KState} (R : Room s) (z : UInt64) (nb : ¬ Flushing (cpuOf s) → ((cpuOf s).reg 0 = B.copy) → ¬ Brings (cpuOf s))
    (ok : z = 0 → ((cpuOf s).reg 0 ≠ B.fn 40) ∧ ((cpuOf s).reg 0 ≠ B.fn 312) ∧ ((cpuOf s).reg 0 ≠ B.fn 152) ∧ (∀ (i : Nat) (q : UInt64), Calls i q (cpuOf s) → ((cpuOf s).reg 0 ≠ (Boots.firm (B := B)).read i) ∧ ((cpuOf s).reg 0 ≠ (Boots.firm (B := B)).write i))) :
    ∃ (s' : X86KState), (∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = z) ∧ ((cpuOf s').mem = (cpuOf s).mem) := by
  obtain ⟨s', h1, h2, h3⟩ := window_met R Code.REC [] z (Nat.le_refl _) (by decide)
  have m : (cpuOf s').mem = (cpuOf s).mem := by show memOf s' = memOf s; rw [h3]; exact write_nil _ _
  have z' : (cpuOf s').reg 0 = z := h2
  refine ⟨s', fun d => ⟨h1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩, z', m⟩
  · exact fun i q c e => ⟨rfl, fun _ _ => by rw [m], fun h => absurd e ((ok (z'.symm.trans h)).2.2.2 i q c).1⟩
  · exact fun i q c e => ⟨m, fun _ _ _ => rfl, fun h => absurd e ((ok (z'.symm.trans h)).2.2.2 i q c).2, fun _ _ h => h⟩
  · exact fun _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun a b n h0 h1 h2 h3 h4 h5 h6 => ⟨rfl, fun o => absurd (.inr ⟨a, b, n, h1, h2, h3, h4, h5, h6⟩) (nb o h0)⟩
  · exact fun _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ => ⟨rfl, m⟩
  · exact fun _ _ => ⟨rfl, m⟩
  · exact fun _ _ => ⟨rfl, m⟩
  · exact fun _ _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ _ => ⟨rfl, m⟩
  · exact fun o a n h0 h1 h2 h3 h4 => absurd (.inl ⟨a, n, h1, h2, h3, h4⟩) (nb o h0)
  · exact fun _ _ _ _ _ _ _ _ => by rw [m]
  · exact fun _ _ _ _ _ => m
  · exact fun _ _ => m
  · exact fun _ _ _ _ _ _ => by rw [m]
  · exact fun _ _ _ _ => m
  · exact fun _ => m
  · exact fun _ _ => m
  · exact fun e _ _ _ _ _ => ⟨fun _ _ _ => by rw [m], fun h => absurd e (ok (z'.symm.trans h)).1⟩
  · exact fun e _ _ _ _ _ _ => ⟨fun _ _ => by rw [m], fun h => absurd e (ok (z'.symm.trans h)).2.1⟩
  · exact fun _ _ e _ _ _ _ => ⟨fun _ _ => by rw [m], fun h => absurd e (ok (z'.symm.trans h)).2.2.1⟩
  · exact fun _ _ _ _ _ _ => by rw [m]
open Classical in
/-- the disks behind an answer: a write has been done -/
noncomputable def after (s : X86KState) (d : Disks) : Disks := if (¬ Flushing (cpuOf s)) ∧ (∃ (i : Nat) (q : UInt64), (Calls i q (cpuOf s)) ∧ ((cpuOf s).reg 0 = (Boots.firm (B := B)).write i)) then fun e b => if (e < B.devs) ∧ ((cpuOf s).reg 1 = (Boots.firm (B := B)).this e) ∧ (b = ((cpuOf s).reg 8).toNat) then Base.slice (memOf s) Code.BUF 512 else d e b else d
theorem after_no {s : X86KState} (h : Flushing (cpuOf s) ∨ ¬ ∃ (i : Nat) (q : UInt64), (Calls i q (cpuOf s)) ∧ ((cpuOf s).reg 0 = (Boots.firm (B := B)).write i)) (d : Disks) : after s d = d := by
  unfold after; rw [if_neg]; rintro ⟨a, b⟩; exact h.elim a fun n => n b
/-- **WriteBlocks: it is done** -/
theorem gate_put (A : Apart B) (fw : ∀ (n i : Nat), n < 256 → B.w8 (B.block i + 32) ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800) {s : X86KState} (R : Room s) (ns : ¬ Flushing (cpuOf s)) {i : Nat} {q : UInt64} (cl : Calls i q (cpuOf s)) (g0 : (cpuOf s).reg 0 = (Boots.firm (B := B)).write i) :
    ∃ (s' : X86KState), (∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', after s d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ ((cpuOf s').mem = (cpuOf s).mem) := by
  obtain ⟨s', k1, k2, k3⟩ := window_met R Code.REC [] 0 (Nat.le_refl _) (by decide)
  have m : (cpuOf s').mem = (cpuOf s).mem := by show memOf s' = memOf s; rw [k3]; exact write_nil _ _
  have g0' : (cpuOf s).reg 0 = B.w8 (B.block i + 32) := g0
  have k : ∀ (j : Nat), j < 13 → (cpuOf s).reg 0 ≠ kinds (B := B) j := fun j hj e => A.write i j hj (g0'.symm.trans e)
  have one : ∀ {j : Nat} {q' : UInt64}, Calls j q' (cpuOf s) → (j = i) ∧ (q' = q) := fun c' => by
    obtain ⟨_, _, h3, a1, _, a2, _⟩ := cl; obtain ⟨_, _, lt, b1, _, b2, _⟩ := c'; exact ⟨A.this _ _ lt h3 (b1.symm.trans a1), b2.symm.trans a2⟩
  have hh : (¬ Flushing (cpuOf s)) ∧ (∃ (i : Nat) (q : UInt64), (Calls i q (cpuOf s)) ∧ ((cpuOf s).reg 0 = (Boots.firm (B := B)).write i)) := ⟨ns, i, q, cl, g0⟩
  have af : ∀ (d : Disks), after s d = fun e b => if e = i ∧ b = q.toNat then Base.slice (memOf s) Code.BUF 512 else d e b := fun d => by
    obtain ⟨_, _, h3, a1, _, a2, _⟩ := cl
    unfold after; rw [if_pos hh]; funext e b
    have x : ((e < B.devs) ∧ ((cpuOf s).reg 1 = (Boots.firm (B := B)).this e) ∧ (b = ((cpuOf s).reg 8).toNat)) ↔ (e = i ∧ b = q.toNat) := ⟨fun ⟨x1, x2, x3⟩ => ⟨A.this _ _ x1 h3 (x2.symm.trans a1), x3.trans (by rw [a2])⟩, fun ⟨x1, x2⟩ => ⟨x1 ▸ h3, by rw [x1]; exact a1, by rw [a2]; exact x2⟩⟩
    by_cases y : e = i ∧ b = q.toNat
    · rw [if_pos (x.2 y), if_pos y]
    · rw [if_neg fun w => y (x.1 w), if_neg y]
  refine ⟨s', fun d => ⟨k1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, k2, m⟩
  · exact fun j _ _ e => absurd (e.symm.trans g0') (A.both j i)
  · intro j q' c' _; obtain ⟨rfl, rfl⟩ := one c'; dsimp only; rw [af]
    refine ⟨m, fun e b x => if_neg (by omega), fun _ => if_pos ⟨rfl, rfl⟩, fun e b l => ?_⟩
    dsimp only; split
    · exact Base.slice_len _ _ _
    · exact l
  · exact fun _ e => absurd e (k 3 (by decide))
  · exact fun _ _ e => absurd e (k 0 (by decide))
  · exact fun _ _ _ e => absurd e (k 0 (by decide))
  · exact fun e => absurd e (k 2 (by decide))
  · exact fun e => absurd e (k 11 (by decide))
  · exact fun e => absurd e (k 4 (by decide))
  · exact fun e => absurd e (k 9 (by decide))
  · exact fun e => absurd e (k 10 (by decide))
  · exact fun n l e1 e2 => absurd ⟨(n, l), e1, e2⟩ ns
  · exact fun n hn e => absurd (g0'.symm.trans e) (fw n i hn)
  · exact fun _ _ _ e => absurd e (k 0 (by decide))
  · exact fun _ _ e => absurd e (k 0 (by decide))
  · exact fun e => absurd e (k 5 (by decide))
  · exact fun e => absurd e (k 8 (by decide))
  · exact fun e => absurd e (k 7 (by decide))
  · exact fun e => absurd e (k 0 (by decide))
  · exact fun e => absurd e (k 12 (by decide))
  · exact fun e => absurd e (k 4 (by decide))
  · exact fun e => absurd e (k 1 (by decide))
  · exact fun e => absurd e (k 6 (by decide))
  · exact fun _ _ e => absurd e (k 3 (by decide))
  · exact fun _ e => absurd e (k 3 (by decide))
  · intro w; exfalso; cases w with
    | look _ _ e _ _ _ _ => exact k 0 (by decide) e
    | peek _ _ e _ _ _ => exact k 0 (by decide) e
    | dog e _ _ _ _ => exact k 5 (by decide) e
    | clear e _ => exact k 8 (by decide) e
    | room e _ _ _ _ _ => exact k 1 (by decide) e
    | zero e _ _ _ => exact k 7 (by decide) e
    | put e _ _ _ => exact k 0 (by decide) e
    | note e => exact k 12 (by decide) e
    | stall e _ => exact k 4 (by decide) e
    | devs e _ _ _ _ _ _ => exact k 6 (by decide) e
    | open' _ _ e _ _ _ _ => exact k 3 (by decide) e
    | ask _ e _ _ => exact k 3 (by decide) e
/-- the labels behind the calls of the start where 0 means: it is there; and where 0 means: it is not -/
def zeros : List Nat := [120, 123, 105, 108]
def ones : List Nat := [122, 124, 128]
theorem apart_marks : ∀ n ∈ zeros, ∀ k ∈ ones, place n ≠ place k := by decide +kernel
theorem apart_there : ∀ n ∈ [267, 268], ∀ k ∈ ones, place n ≠ place k := by decide +kernel
open Classical in
noncomputable def zof (s : X86KState) : UInt64 := if ∃ n ∈ ones, (cpuOf s).reg 15 = place n then 1 else 0
theorem zof_zero {s : X86KState} {n : Nat} (e : (cpuOf s).reg 15 = place n) (no : ∀ k ∈ ones, place n ≠ place k) : zof s = 0 := by
  unfold zof; rw [if_neg]; rintro ⟨k, hk, x⟩; exact no k hk (e.symm.trans x)
theorem zof_one {s : X86KState} {n : Nat} (e : (cpuOf s).reg 15 = place n) (h : n ∈ ones) : zof s ≠ 0 := by
  unfold zof; rw [if_pos ⟨n, h, e⟩]; decide
/-- **a good answer**: `k`: the key that is pressed, if any -/
structure Well (k : Option Nat) (s s' : X86KState) : Prop where
  zero : Wants (cpuOf s) → ∀ n ∈ zeros, (cpuOf s).reg 15 = place n → (cpuOf s').reg 0 = 0
  one : Wants (cpuOf s) → ∀ n ∈ ones, (cpuOf s).reg 15 = place n → (cpuOf s').reg 0 ≠ 0
  disk : ¬ Flushing (cpuOf s) → ∀ (i : Nat), ((cpuOf s).reg 0 = (Boots.firm (B := B)).read i ∨ (cpuOf s).reg 0 = (Boots.firm (B := B)).write i) → (cpuOf s').reg 0 = 0
  there : ((cpuOf s).reg 15 = place 267 ∨ (cpuOf s).reg 15 = place 268) → (cpuOf s).reg 0 = B.fn 152 → (cpuOf s).reg 8 = UInt64.ofNat (Code.V + 12288) + B.add → Found (F := Boots.firm (B := B)) 0 (cpuOf s')
  name : (cpuOf s).reg 15 = place 236 → (cpuOf s).reg 0 = B.copy → (cpuOf s).reg 1 = UInt64.ofNat (Code.V + 12352) + B.add → (cpuOf s).reg 8 = UInt64.ofNat 8 → ld8 (cpuOf s').mem (Code.V + 12352) = B.w8 ((cpuOf s).reg 2)
  key : (cpuOf s).reg 15 = place 211 → (cpuOf s).reg 0 = B.w8 (B.keys + 8) → letterOf (cpuOf s') = k.getD 0
/-- the start asks nine functions -/
theorem wants_kind {c : Cpu} (w : Wants c) : ∃ (j : Nat), (j < 13) ∧ (j ∉ [2, 9, 10, 11]) ∧ (c.reg 0 = kinds (B := B) j) := by
  cases w with
  | look _ _ e _ _ _ _ => exact ⟨0, by decide, by decide, e⟩
  | peek _ _ e _ _ _ => exact ⟨0, by decide, by decide, e⟩
  | dog e _ _ _ _ => exact ⟨5, by decide, by decide, e⟩
  | clear e _ => exact ⟨8, by decide, by decide, e⟩
  | room e _ _ _ _ _ => exact ⟨1, by decide, by decide, e⟩
  | zero e _ _ _ => exact ⟨7, by decide, by decide, e⟩
  | put e _ _ _ => exact ⟨0, by decide, by decide, e⟩
  | note e => exact ⟨12, by decide, by decide, e⟩
  | stall e _ => exact ⟨4, by decide, by decide, e⟩
  | devs e _ _ _ _ _ _ => exact ⟨6, by decide, by decide, e⟩
  | open' _ _ e _ _ _ _ => exact ⟨3, by decide, by decide, e⟩
  | ask _ e _ _ => exact ⟨3, by decide, by decide, e⟩
theorem marks_calm : ∀ n ∈ zeros ++ ones ++ [267, 268, 236, 211], ∀ q ∈ Sites, place n ≠ place q.1 := by decide +kernel
/-- **to each call there is a good answer** -/
theorem answers (H : Fair B) (A : Apart B) (one : B.devs = 1) (fw : ∀ (n i : Nat), n < 256 → B.w8 (B.block i + 32) ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800) {s : X86KState} (R : Room s) (k : Option Nat) (hk : ∀ x ∈ k, x < 65536) (v : List UInt8) :
    ∃ (s' : X86KState), (∀ (d : Disks), (∀ (i : Nat) (q : UInt64), ¬ Flushing (cpuOf s) → Calls i q (cpuOf s) → (cpuOf s).reg 0 = (Boots.firm (B := B)).read i → d i q.toNat = v) → Gate ⟨s, d⟩ ⟨s', after s d⟩) ∧ (Well k s s') := by
  classical
  let d0 : Disks := fun _ _ => v
  by_cases fl : Flushing (cpuOf s)
  · obtain ⟨s', G, z, m⟩ := gate_calm R 1 (fun n => absurd fl n) (fun h => by cases h)
    have no : ∀ {C : Prop} {n : Nat}, n ∈ zeros ++ ones ++ [267, 268, 236, 211] → (cpuOf s).reg 15 = place n → C := fun hn e => absurd fl (not_flushing e (marks_calm _ hn))
    exact ⟨s', fun d _ => by rw [after_no (.inl fl)]; exact G d, fun _ n hn e => no (List.mem_append_left _ (List.mem_append_left _ hn)) e, fun _ n hn e => no (List.mem_append_left _ (List.mem_append_right _ hn)) e, fun n => absurd fl n, fun e => e.elim (no (by decide)) (no (by decide)), fun e => no (by decide) e, fun e => no (by decide) e⟩
  -- a block
  by_cases rw' : ∃ (i : Nat), (cpuOf s).reg 0 = (Boots.firm (B := B)).read i ∨ (cpuOf s).reg 0 = (Boots.firm (B := B)).write i
  · obtain ⟨i, e⟩ := rw'
    have no : ∀ (j : Nat), j < 13 → (cpuOf s).reg 0 ≠ kinds (B := B) j := fun j hj x => by
      rcases e with e | e
      · exact A.read i j hj (e.symm.trans x)
      · exact A.write i j hj (e.symm.trans x)
    have W : ∀ (s' : X86KState), (cpuOf s').reg 0 = 0 → Well k s s' := fun s' z => ⟨fun _ _ _ _ => z, fun w => by obtain ⟨j, hj, _, x⟩ := wants_kind w; exact absurd x (no j hj), fun _ _ _ => z, fun _ x => absurd x (no 3 (by decide)), fun _ x => absurd x (no 0 (by decide)), fun _ x => absurd x (no 11 (by decide))⟩
    by_cases rd : ∃ (i : Nat) (q : UInt64), (Calls i q (cpuOf s)) ∧ ((cpuOf s).reg 0 = (Boots.firm (B := B)).read i)
    · obtain ⟨i, q, c, e⟩ := rd; obtain ⟨s', G, z, _⟩ := gate_reads A R d0 c e fl
      have nw : ∀ (j : Nat), (cpuOf s).reg 0 ≠ (Boots.firm (B := B)).write j := fun j x => A.both i j (e.symm.trans x)
      exact ⟨s', fun d hd => by rw [after_no (.inr fun ⟨j, _, _, x⟩ => nw j x)]; exact G.other (fun i q c e _ => (hd i q fl c e).symm) nw, W s' z⟩
    by_cases wr : ∃ (i : Nat) (q : UInt64), (Calls i q (cpuOf s)) ∧ ((cpuOf s).reg 0 = (Boots.firm (B := B)).write i)
    · obtain ⟨i, q, c, e⟩ := wr; obtain ⟨s', G, z, _⟩ := gate_put A fw R fl c e
      exact ⟨s', fun d _ => G d, W s' z⟩
    · obtain ⟨s', G, z, _⟩ := gate_calm R 0 (fun _ x => absurd x (no 0 (by decide))) (fun _ => ⟨no 1 (by decide), no 6 (by decide), no 3 (by decide), fun i q c => ⟨fun x => rd ⟨i, q, c, x⟩, fun x => wr ⟨i, q, c, x⟩⟩⟩)
      exact ⟨s', fun d _ => by rw [after_no (.inr wr)]; exact G d, W s' z⟩
  have nr : ∀ (i : Nat), ((cpuOf s).reg 0 ≠ (Boots.firm (B := B)).read i) ∧ ((cpuOf s).reg 0 ≠ (Boots.firm (B := B)).write i) := fun i => ⟨fun x => rw' ⟨i, .inl x⟩, fun x => rw' ⟨i, .inr x⟩⟩
  have keep : ∀ (d : Disks), after s d = d := after_no (.inr fun ⟨i, _, _, x⟩ => (nr i).2 x)
  have disk : ∀ {C : Prop}, ¬ Flushing (cpuOf s) → ∀ (i : Nat), ((cpuOf s).reg 0 = (Boots.firm (B := B)).read i ∨ (cpuOf s).reg 0 = (Boots.firm (B := B)).write i) → C := fun _ i x => x.elim (fun x => absurd x (nr i).1) (fun x => absurd x (nr i).2)
  have far : ∀ {s' : X86KState}, Gate ⟨s, d0⟩ ⟨s', d0⟩ → ∀ (d : Disks), Gate ⟨s, d⟩ ⟨s', after s d⟩ := fun G d => by rw [keep]; exact G.other (fun i _ _ x => absurd x (nr i).1) fun i => (nr i).2
  have no : ∀ {C : Prop} {j : Nat} (i : Nat), (cpuOf s).reg 0 = kinds (B := B) j → (cpuOf s).reg 0 = kinds (B := B) i → j < 13 → i < 13 → j ≠ i → C := fun i e x hj hi n => absurd (A.one _ i hj hi (e.symm.trans x)) n
  -- CopyMem
  by_cases c0 : (cpuOf s).reg 0 = B.copy
  · have W : ∀ (s' : X86KState), (cpuOf s').reg 0 = zof s → ((cpuOf s).reg 1 = UInt64.ofNat (Code.V + 12352) + B.add → (cpuOf s).reg 8 = UInt64.ofNat 8 → ld8 (cpuOf s').mem (Code.V + 12352) = B.w8 ((cpuOf s).reg 2)) → Well k s s' := fun s' z h =>
      ⟨fun _ n hn e' => z.trans (zof_zero e' (apart_marks n hn)), fun _ n hn e' => by rw [z]; exact zof_one e' hn, disk, fun _ x => no (j := 0) 3 c0 x (by decide) (by decide) (by decide), fun _ _ => h, fun _ x => no (j := 0) 11 c0 x (by decide) (by decide) (by decide)⟩
    by_cases w : ∃ (a n : Nat), ((cpuOf s).reg 1 = UInt64.ofNat a + B.add) ∧ ((cpuOf s).reg 8 = UInt64.ofNat n) ∧ (Code.REC ≤ a) ∧ (a + n ≤ LIMIT) ∧ (a < LIMIT)
    · obtain ⟨a, n, h1, h8, lo, hi, ha⟩ := w; obtain ⟨s', G, z, m⟩ := gate_copies H A R (zof s) fl c0 h1 h8 lo hi ha
      refine ⟨s', fun d _ => by rw [keep]; exact G d, W s' z fun e1 e8 => ?_⟩
      rw [show LIMIT = 2684354560 from rfl] at hi ha
      have ea := real_one (by nums; omega) (by omega) (e1.symm.trans h1); have en := num_one (by omega) (by omega) (e8.symm.trans h8)
      subst ea en; rw [m, ← Nat.add_zero (Code.V + 12352), ld_copied _ _ _ 0 _ (by decide)]; exact congrArg B.w8 (by simp)
    have nw : (cpuOf s).reg 1 = UInt64.ofNat (Code.V + 12352) + B.add → (cpuOf s).reg 8 = UInt64.ofNat 8 → False := fun e1 e8 => w ⟨_, _, e1, e8, by decide, by decide, by decide⟩
    by_cases g : ∃ (a b n : Nat), ((cpuOf s).reg 1 = B.boss + UInt64.ofNat b) ∧ ((cpuOf s).reg 2 = UInt64.ofNat (Code.W + a) + B.add) ∧ ((cpuOf s).reg 8 = UInt64.ofNat n) ∧ (a + n ≤ 0x12000000) ∧ (0x8000 ≤ b) ∧ (b + n ≤ 0xA000)
    · obtain ⟨a, b, n, h1, h2, h8, ha, hb, hc⟩ := g; obtain ⟨s', G, z⟩ := gate_boss H R (zof s) fl c0 h1 h2 h8 ha hb hc
      exact ⟨s', fun d _ => by rw [keep]; exact G d, W s' z fun e1 e8 => (nw e1 e8).elim⟩
    · obtain ⟨s', G, z, _⟩ := gate_calm R (zof s) (fun _ _ br => by
        rcases br with ⟨a, n, h1, h8, _, sh⟩ | x
        · unfold Shelf at sh; rw [num_DEV] at sh; nums at sh; exact w ⟨a, n, h1, h8, by nums; omega, by rw [show LIMIT = 2684354560 from rfl]; omega, by rw [show LIMIT = 2684354560 from rfl]; omega⟩
        · exact g x) (fun _ => ⟨fun x => no (j := 0) 1 c0 x (by decide) (by decide) (by decide), fun x => no (j := 0) 6 c0 x (by decide) (by decide) (by decide), fun x => no (j := 0) 3 c0 x (by decide) (by decide) (by decide), fun i _ _ => nr i⟩)
      exact ⟨s', fun d _ => by rw [keep]; exact G d, W s' z fun e1 e8 => (nw e1 e8).elim⟩
  have nb : ∀ {C : Prop}, ¬ Flushing (cpuOf s) → (cpuOf s).reg 0 = B.copy → C := fun _ x => absurd x c0
  -- ReadKeyStroke
  by_cases c11 : (cpuOf s).reg 0 = B.w8 (B.keys + 8)
  · have W : ∀ (s' : X86KState), letterOf (cpuOf s') = k.getD 0 → Well k s s' := fun s' h => by
      have nw : ¬ Wants (cpuOf s) := fun w => by obtain ⟨j, hj, hn, x⟩ := wants_kind w; exact no (j := 11) j c11 x (by decide) hj (fun e => hn (by rw [← e]; decide))
      exact ⟨fun w => absurd w nw, fun w => absurd w nw, disk, fun _ x => no (j := 11) 3 c11 x (by decide) (by decide) (by decide), fun _ x => absurd x c0, fun _ _ => h⟩
    cases k with
    | none =>
      obtain ⟨s', G, z, _⟩ := gate_calm R 1 nb (fun h => by cases h)
      exact ⟨s', fun d _ => by rw [keep]; exact G d, W s' (by unfold letterOf; rw [if_neg (by rw [z]; decide)]; rfl)⟩
    | some x =>
      have hx := hk x rfl
      obtain ⟨s', G, z, sl⟩ := gate_keys A R d0 fl [0, 0, UInt8.ofNat x, UInt8.ofNat (x / 256)] rfl c11
      refine ⟨s', fun d _ => far G d, W s' ?_⟩
      have a : ∀ (i : Nat), i < 4 → (cpuOf s').mem (Code.V + 104 + i) = [0, 0, UInt8.ofNat x, UInt8.ofNat (x / 256)].getD i 0 := fun i hi => by rw [← sl, Base.slice_get _ _ _ _ hi]
      unfold letterOf; rw [if_pos z, a 2 (by decide), a 3 (by decide)]
      show (UInt8.ofNat x).toNat + 256 * (UInt8.ofNat (x / 256)).toNat = x
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']; omega
  have key : ∀ {C : Prop}, (cpuOf s).reg 15 = place 211 → (cpuOf s).reg 0 = B.w8 (B.keys + 8) → C := fun _ x => absurd x c11
  by_cases z1 : zof s = 1
  · obtain ⟨s', G, z, _⟩ := gate_calm R 1 nb (fun h => by cases h)
    exact ⟨s', fun d _ => by rw [keep]; exact G d, fun _ n hn e' => (by rw [zof_zero e' (apart_marks n hn)] at z1; cases z1), fun _ n hn e' => by rw [z]; decide, disk, fun e' _ _ => e'.elim (fun e' => by rw [zof_zero e' (apart_there _ (by decide))] at z1; cases z1) (fun e' => by rw [zof_zero e' (apart_there _ (by decide))] at z1; cases z1), fun _ x => absurd x c0, key⟩
  have z0 : zof s = 0 := by unfold zof at z1 ⊢; split at z1; exact absurd rfl z1; rename_i h; exact if_neg h
  have on : ∀ {C : Prop}, ∀ n ∈ ones, (cpuOf s).reg 15 = place n → C := fun n hn e' => absurd z0 (zof_one e' hn)
  by_cases c3 : (cpuOf s).reg 0 = B.fn 152
  · by_cases o : ((cpuOf s).reg 8 = UInt64.ofNat (Code.V + 160) + B.add) ∧ ((cpuOf s).reg 1 = B.w8 (B.list + UInt64.ofNat (8 * 0)))
    · obtain ⟨s', G, z, _⟩ := gate_opens A R d0 fl (i := 0) (by omega) c3 o.2 o.1
      exact ⟨s', fun d _ => far G d, fun _ _ _ _ => z, fun _ => on, disk, fun _ _ e8 => absurd (real_one (by nums; omega) (by nums; omega) (e8.symm.trans o.1)) (by decide), fun _ x => absurd x c0, key⟩
    by_cases o' : ∃ (x : Nat), (Sand.Room x 8) ∧ ((cpuOf s).reg 8 = UInt64.ofNat x + B.add)
    · obtain ⟨x, r, e8⟩ := o'; obtain ⟨s', G, z, at'⟩ := gate_places A R d0 fl (B.block 0) r c3 e8
      refine ⟨s', fun d _ => far G d, fun _ _ _ _ => z, fun _ => on, disk, fun _ _ e8' => ⟨z, ?_⟩, fun _ x => absurd x c0, key⟩
      unfold Sand.Room at r; nums at r
      have ex := real_one (by nums; omega) (by omega) (e8'.symm.trans e8); rw [ex]; exact at'
    · obtain ⟨s', G, z, _⟩ := gate_calm R 1 nb (fun h => by cases h)
      refine ⟨s', fun d _ => by rw [keep]; exact G d, fun w => ?_, fun _ => on, disk, fun _ _ e8 => absurd ⟨_, by unfold Sand.Room; nums; omega, e8⟩ o', fun _ x => absurd x c0, key⟩
      exfalso; cases w with
      | look _ _ e _ _ _ _ => exact c0 e
      | peek _ _ e _ _ _ => exact c0 e
      | dog e _ _ _ _ => exact no (j := 3) 5 c3 e (by decide) (by decide) (by decide)
      | clear e _ => exact no (j := 3) 8 c3 e (by decide) (by decide) (by decide)
      | room e _ _ _ _ _ => exact no (j := 3) 1 c3 e (by decide) (by decide) (by decide)
      | zero e _ _ _ => exact no (j := 3) 7 c3 e (by decide) (by decide) (by decide)
      | put e _ _ _ => exact c0 e
      | note e => exact no (j := 3) 12 c3 e (by decide) (by decide) (by decide)
      | stall e _ => exact no (j := 3) 4 c3 e (by decide) (by decide) (by decide)
      | devs e _ _ _ _ _ _ => exact no (j := 3) 6 c3 e (by decide) (by decide) (by decide)
      | open' i hi _ e1 _ _ e8 => obtain rfl : i = 0 := by omega
                                  exact o ⟨e8, e1⟩
      | ask x _ e8 r => exact o' ⟨x, r, e8⟩
  have hd : ∀ {C : Prop}, ((cpuOf s).reg 15 = place 267 ∨ (cpuOf s).reg 15 = place 268) → (cpuOf s).reg 0 = B.fn 152 → (cpuOf s).reg 8 = UInt64.ofNat (Code.V + 12288) + B.add → C := fun _ x => absurd x c3
  by_cases c1 : (cpuOf s).reg 0 = B.fn 40
  · obtain ⟨s', G, z, _⟩ := gate_rooms A R d0 fl c1
    exact ⟨s', fun d _ => far G d, fun _ _ _ _ => z, fun _ => on, disk, hd, fun _ x => absurd x c0, key⟩
  by_cases c6 : (cpuOf s).reg 0 = B.fn 312
  · obtain ⟨s', G, z, _⟩ := gate_devs A R d0 fl c6
    exact ⟨s', fun d _ => far G d, fun _ _ _ _ => z, fun _ => on, disk, hd, fun _ x => absurd x c0, key⟩
  · obtain ⟨s', G, z, _⟩ := gate_calm R 0 nb (fun _ => ⟨c1, c6, c3, fun i _ _ => nr i⟩)
    exact ⟨s', fun d _ => by rw [keep]; exact G d, fun _ _ _ _ => z, fun _ => on, disk, hd, fun _ x => absurd x c0, key⟩
end
end Sand.Bytes
