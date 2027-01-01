-- SPDX-License-Identifier: GPL-2.0-only
import ProgramSys
import Confined
/-! # sandbox/sys.lean keeps the rules of spec/Sandbox.lean
`only_with_a_right`: whatever its input is, `sys` never gives the order to write a block unless the process that asks for it has the right to write this block. `reads`, `writes`, `starts`: the answer to a request is the one of `serve`. All about the Lean source of `sys`; the base, the ring switch and the compiler are other matters (SANDBOX.md). -/
namespace Sys
open Sandbox (Space Rights)
/-! ## Records -/
abbrev Rec := UInt64 × UInt64 × UInt64 × UInt64
def enc (r : Rec) : List UInt8 := rcd [] r.1 r.2.1 r.2.2.1 r.2.2.2 []
theorem w4_eq (x : List UInt8) (a : UInt64) (o : List UInt8) : w4 x a o = o ++ w4 [] a [] := by simp [w4, put]
theorem rcd_eq (x : List UInt8) (k a b c : UInt64) (o : List UInt8) : rcd x k a b c o = o ++ enc (k, a, b, c) := by simp [rcd, enc, w4, put]
/-- `k` spaces of 16 bytes from `p` on -/
def spaces : Nat → List UInt8 → UInt64 → List Space
  | 0, _, _ => []
  | k + 1, x, p => ⟨(l8 x p).toNat, (l8 x (p + 8)).toNat⟩ :: spaces k x (p + 16)
/-- the rights of the process that asks, as they stand in the input of `sys` -/
def rights' (x : List UInt8) : Rights := ⟨spaces (l8 x 704).toNat x 720, spaces (l8 x 712).toNat x 848, decide ((l8 x 976).toNat % 2 = 1), false, decide ((l8 x 976).toNat / 2 % 2 = 1)⟩
/-- which blocks: only the spaces count -/
theorem spaces_within {r w : List Space} {a b c a' b' c' : Bool} {L : Rights} (h : (⟨r, w, a, b, c⟩ : Rights).within L) : (⟨r, w, a', b', c'⟩ : Rights).within L := ⟨h.1, h.2⟩
/-- an order to write comes only if `W` (a process has just asked), is for our disk, for the block that the process asked for (request 2, block in rdi), and it has the right -/
def Fair (W : Prop) (x : List UInt8) (r : Rec) : Prop := r.1 = 6 → (W) ∧ (r.2.1 = g x 9) ∧ (r.2.2.1 = rg x 7) ∧ (r.2.2.2 = rg x 7 >>> 32) ∧ (rg x 0 = 2) ∧ (Sandbox.may (rights' x).write (rg x 7).toNat)
def Made (W : Prop) (x o : List UInt8) : Prop := ∃ l : List Rec, (o = l.flatMap enc) ∧ (∀ r ∈ l, (r.1.toNat < 256) ∧ (Fair W x r))
variable {W : Prop}
theorem nil_m (x : List UInt8) : Made W x [] := ⟨[], rfl, by simp⟩
theorem rcd_m {x o : List UInt8} {k a b c : UInt64} (hk : k.toNat < 256) (hf : Fair W x (k, a, b, c)) (h : Made W x o) : Made W x (rcd x k a b c o) := by
  obtain ⟨l, rfl, hl⟩ := h
  refine ⟨l ++ [(k, a, b, c)], by simp [rcd_eq], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with q | q
  · exact hl r q
  · rw [List.mem_singleton.mp q]; exact ⟨hk, hf⟩
/-! ## The checks -/
theorem may_of (n : Nat) : ∀ (x : List UInt8) (p k b : UInt64), may n x p k b = 1 → Sandbox.may (spaces k.toNat x p) b.toNat := by
  induction n with
  | zero => intro x p k b h; simp [may] at h
  | succ n ih =>
    intro x p k b h; rw [may] at h; split at h
    · simp at h
    · rename_i hk; have hk' : k ≠ 0 := by simpa using hk
      obtain ⟨e, h0⟩ := pred_nat k hk'; rw [show k.toNat = (k - 1).toNat + 1 by omega, spaces]; split at h
      · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at c; obtain ⟨c1, c2⟩ := c
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 c1)] at c2; exact ⟨_, List.mem_cons_self, c1, by dsimp only; omega⟩
      · obtain ⟨s, m, i⟩ := ih _ _ _ _ h; exact ⟨s, List.mem_cons_of_mem _ m, i⟩
theorem may_to (n : Nat) : ∀ (x : List UInt8) (p k b : UInt64), k.toNat ≤ n → Sandbox.may (spaces k.toNat x p) b.toNat → may n x p k b = 1 := by
  induction n with
  | zero => intro x p k b h ⟨s, m, _⟩; rw [show k.toNat = 0 by omega] at m; simp [spaces] at m
  | succ n ih =>
    intro x p k b h m; rw [may]; split
    · rename_i hk; have : k = 0 := by simpa using hk
      subst this; obtain ⟨s, m, _⟩ := m; simp [spaces] at m
    · rename_i hk; have hk' : k ≠ 0 := by simpa using hk
      obtain ⟨e, h0⟩ := pred_nat k hk'; rw [show k.toNat = (k - 1).toNat + 1 by omega, spaces] at m; split
      · rfl
      · rename_i c; obtain ⟨s, m, i1, i2⟩ := m; rcases List.mem_cons.mp m with q | q
        · subst q; exfalso; apply c; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; dsimp only at i1 i2
          exact ⟨i1, by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 i1)]; omega⟩
        · exact ih _ _ _ _ (by omega) ⟨s, q, i1, i2⟩
theorem may_iff (x : List UInt8) (p k b : UInt64) (h : k.toNat ≤ 9) : may 9 x p k b = 1 ↔ Sandbox.may (spaces k.toNat x p) b.toNat := ⟨may_of 9 x p k b, may_to 9 x p k b h⟩
/-- one space in one of the others -/
theorem inside_iff (n : Nat) : ∀ (x : List UInt8) (p k s : UInt64), k.toNat ≤ n → (inside n x p k s = 1 ↔ ∃ t ∈ spaces k.toNat x p, Space.inside ⟨(l8 x s).toNat, (l8 x (s + 8)).toNat⟩ t) := by
  induction n with
  | zero => intro x p k s h; rw [show k.toNat = 0 by omega]; simp [inside, spaces]
  | succ n ih =>
    intro x p k s h; rw [inside]; split
    · rename_i hk; have : k = 0 := by simpa using hk
      subst this; simp [spaces]
    · rename_i hk; have hk' : k ≠ 0 := by simpa using hk
      obtain ⟨e, h0⟩ := pred_nat k hk'; rw [show k.toNat = (k - 1).toNat + 1 by omega, spaces]; simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      have key : ((l8 x p ≤ l8 x s && l8 x s - l8 x p ≤ l8 x (p + 8) && l8 x (s + 8) ≤ l8 x (p + 8) - (l8 x s - l8 x p)) = true) ↔ Space.inside ⟨(l8 x s).toNat, (l8 x (s + 8)).toNat⟩ ⟨(l8 x p).toNat, (l8 x (p + 8)).toNat⟩ := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Space.inside]; constructor
        · rintro ⟨⟨a, b⟩, c⟩; have a' := UInt64.le_iff_toNat_le.1 a; have b' := UInt64.le_iff_toNat_le.1 b; have c' := UInt64.le_iff_toNat_le.1 c
          rw [UInt64.toNat_sub_of_le _ _ b] at c'; rw [UInt64.toNat_sub_of_le _ _ a] at b' c'; omega
        · rintro ⟨a, b⟩; have a' := UInt64.le_iff_toNat_le.2 a; have d := UInt64.toNat_sub_of_le _ _ a'
          have b' : l8 x s - l8 x p ≤ l8 x (p + 8) := UInt64.le_iff_toNat_le.2 (by omega)
          exact ⟨⟨a', b'⟩, UInt64.le_iff_toNat_le.2 (by rw [UInt64.toNat_sub_of_le _ _ b']; omega)⟩
      split
      · rename_i c; exact ⟨fun _ => Or.inl (key.1 c), fun _ => rfl⟩
      · rename_i c; rw [ih _ _ _ _ (by omega)]; exact ⟨Or.inr, fun q => q.resolve_left fun d => c (key.2 d)⟩
/-- every space begins and ends where a physical sector does: `l` the first block that begins one, `z` how many blocks it has -/
def Whole (l z : Nat) (sp : List Space) : Prop := ∀ s ∈ sp, (l ≤ s.first) ∧ ((s.first - l) % z = 0) ∧ (s.count % z = 0)
theorem whole_of (n : Nat) : ∀ (x : List UInt8) (p k l z : UInt64), k.toNat < n → whole n x p k l z = 1 → Whole l.toNat z.toNat (spaces k.toNat x p) := by
  induction n with
  | zero => intro x p k l z h; omega
  | succ n ih =>
    intro x p k l z h e; unfold whole at e; split at e
    · rename_i k0; rw [beq_iff_eq] at k0; subst k0; intro s hs; simp [spaces] at hs
    · rename_i hk; have hk' : k ≠ 0 := by simpa using hk
      obtain ⟨e1, _⟩ := pred_nat k hk'
      split at e
      · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c; obtain ⟨⟨⟨_, c1⟩, c2⟩, c3⟩ := c
        have r := ih x (p + 16) (k - 1) l z (by omega) e
        rw [show k.toNat = (k - 1).toNat + 1 by omega, spaces]; intro s hs; rcases List.mem_cons.1 hs with q | q
        · subst q; dsimp only
          have d2 := congrArg UInt64.toNat c2; have d3 := congrArg UInt64.toNat c3
          rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ c1] at d2; rw [UInt64.toNat_mod] at d3
          exact ⟨UInt64.le_iff_toNat_le.1 c1, d2, d3⟩
        · exact r s q
      · simp at e
/-- blocks of one physical sector are allowed together -/
theorem whole_near {l z q c : Nat} {sp : List Space} (w : Whole l z sp) (h : Sandbox.may sp q) (n : l ≤ q → (l ≤ c) ∧ ((c - l) / z = (q - l) / z)) : Sandbox.may sp c := by
  obtain ⟨s, hs, h1, h2⟩ := h; obtain ⟨w1, w2, w3⟩ := w s hs; obtain ⟨n1, n2⟩ := n (by omega)
  refine ⟨s, hs, ?_⟩
  rcases Nat.eq_zero_or_pos z with rfl | zp
  · simp at w3; omega
  · obtain ⟨f, hf⟩ := Nat.dvd_of_mod_eq_zero w2; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero w3
    have a1 : f ≤ (q - l) / z := (Nat.le_div_iff_mul_le zp).2 (by rw [Nat.mul_comm]; omega)
    have a2 : (q - l) / z < f + k := (Nat.div_lt_iff_lt_mul zp).2 (by rw [Nat.mul_comm, Nat.mul_add]; omega)
    rw [← n2] at a1 a2
    have b1 := (Nat.le_div_iff_mul_le zp).1 a1; have b2 := (Nat.div_lt_iff_lt_mul zp).1 a2
    rw [Nat.mul_comm] at b1 b2; rw [Nat.mul_add] at b2; constructor <;> omega
theorem part_iff (n : Nat) : ∀ (x : List UInt8) (p k s j : UInt64), k.toNat ≤ 9 → j.toNat < n → (part n x p k s j = 1 ↔ Sandbox.part (spaces j.toNat x s) (spaces k.toNat x p)) := by
  induction n with
  | zero => intro x p k s j _ h; omega
  | succ n ih =>
    intro x p k s j hk h; rw [part]; split
    · rename_i hj; have : j = 0 := by simpa using hj
      subst this; simp [spaces, Sandbox.part]
    · rename_i hj; have hj' : j ≠ 0 := by simpa using hj
      obtain ⟨e, h0⟩ := pred_nat j hj'; rw [show j.toNat = (j - 1).toNat + 1 by omega, spaces]; have i := inside_iff 9 x p k s hk
      simp only [Sandbox.part, List.forall_mem_cons]; split
      · rename_i c; rw [ih _ _ _ _ _ hk (by omega)]; exact ⟨fun q => ⟨i.1 (by simpa using c), q⟩, fun q => q.2⟩
      · rename_i c; exact ⟨fun q => by simp at q, fun q => absurd (i.2 q.1) (by simpa using c)⟩
/-! ## No order to write without a right: function by function -/
theorem rcd_n {x o : List UInt8} {k a b c : UInt64} (h : Made W x o) (hk : (k.toNat < 256) ∧ (k ≠ 6)) : Made W x (rcd x k a b c o) := rcd_m hk.1 (fun e => absurd e hk.2) h
macro "k_" : tactic => `(tactic| exact rcd_n (by assumption) (by decide))
section
variable {x o : List UInt8}
theorem cp_m (a b n) (h : Made W x o) : Made W x (cp x a b n o) := by unfold cp; k_
theorem pk_m (a s) (h : Made W x o) : Made W x (pk x a s o) := by unfold pk; k_
theorem ce_m (i s) (h : Made W x o) : Made W x (ce x i s o) := pk_m _ _ h
theorem run_m (a n) (h : Made W x o) : Made W x (run x a n o) := by unfold run; k_
theorem zer_m (a n) (h : Made W x o) : Made W x (zer x a n o) := by unfold zer; k_
theorem halt_m (h : Made W x o) : Made W x (halt x o) := by unfold halt; k_
theorem load_m (s) (h : Made W x o) : Made W x (load x s o) := by unfold load; k_
theorem fetch_m (s) (h : Made W x o) : Made W x (fetch x s o) := by unfold fetch; k_
theorem r5_m (a b c) (h : Made W x o) : Made W x (rcd x 5 a b c o) := by k_
theorem r4_m (a b c) (h : Made W x o) : Made W x (rcd x 4 a b c o) := by k_
theorem r8_m (a b c) (h : Made W x o) : Made W x (rcd x 8 a b c o) := by k_
theorem r9_m (a b c) (h : Made W x o) : Made W x (rcd x 9 a b c o) := by k_
theorem r10_m (a b c) (h : Made W x o) : Made W x (rcd x 10 a b c o) := by k_
theorem r12_m (a b c) (h : Made W x o) : Made W x (rcd x 12 a b c o) := by k_
theorem r13_m (a b c) (h : Made W x o) : Made W x (rcd x 13 a b c o) := by k_
theorem r14_m (a b c) (h : Made W x o) : Made W x (rcd x 14 a b c o) := by k_
end
/-- one step: a function whose lemma is there, or a case -/
syntax "made" : tactic
macro_rules | `(tactic| made) => `(tactic| repeat' (first | with_reducible assumption | with_reducible exact nil_m _ | with_reducible apply cp_m | with_reducible apply ce_m | with_reducible apply pk_m | with_reducible apply run_m | with_reducible apply zer_m | with_reducible apply halt_m | with_reducible apply load_m | with_reducible apply r5_m | with_reducible apply r4_m | with_reducible apply r8_m | with_reducible apply r9_m | with_reducible apply r10_m | with_reducible apply r12_m | with_reducible apply r13_m | with_reducible apply r14_m | split))
section
variable {x o : List UInt8}
theorem nxt_m (f a n) (h : Made W x o) : Made W x (nxt x f a n o) := by unfold nxt; made
theorem say_m (k a c) (h : Made W x o) : Made W x (say x k a c o) := by unfold say; made
theorem raw_m (a n c) (h : Made W x o) : Made W x (raw x a n c o) := by unfold raw; made
macro_rules | `(tactic| made) => `(tactic| repeat' (first | with_reducible assumption | with_reducible exact nil_m _ | with_reducible apply nxt_m | with_reducible apply say_m | with_reducible apply raw_m | with_reducible apply cp_m | with_reducible apply ce_m | with_reducible apply pk_m | with_reducible apply run_m | with_reducible apply zer_m | with_reducible apply halt_m | with_reducible apply load_m | with_reducible apply r5_m | with_reducible apply r4_m | with_reducible apply r8_m | with_reducible apply r9_m | with_reducible apply r10_m | with_reducible apply r12_m | with_reducible apply r13_m | with_reducible apply r14_m | split))
theorem r16_m (a b c) (h : Made W x o) : Made W x (rcd x 16 a b c o) := by k_
theorem clean_m (h : Made W x o) : Made W x (clean x o) := by unfold clean; refine r16_m _ _ _ ?_; made
theorem prompt_m (h : Made W x o) : Made W x (prompt x o) := by unfold prompt; exact nxt_m _ _ _ (r5_m _ _ _ (ce_m _ _ (say_m _ _ _ (clean_m h))))
theorem bad_m (k) (h : Made W x o) : Made W x (bad x k o) := by unfold bad; exact prompt_m (say_m _ _ _ h)
theorem leave_m (h : Made W x o) : Made W x (leave x o) := by unfold leave; made
theorem quit_m (k) (h : Made W x o) : Made W x (quit x k o) := by unfold quit; exact leave_m (say_m _ _ _ h)
theorem ask_m (n) (h : Made W x o) : Made W x (ask x n o) := by unfold ask; made
theorem go_m (i) (h : Made W x o) : Made W x (go x i o) := by unfold go; made
theorem reg_m (i r s) (h : Made W x o) : Made W x (reg x i r s o) := pk_m _ _ h
macro_rules | `(tactic| made) => `(tactic| repeat' (first | with_reducible assumption | with_reducible exact nil_m _ | with_reducible apply prompt_m | with_reducible apply leave_m | with_reducible apply quit_m | with_reducible apply bad_m | with_reducible apply ask_m | with_reducible apply go_m | with_reducible apply reg_m | with_reducible apply nxt_m | with_reducible apply say_m | with_reducible apply raw_m | with_reducible apply cp_m | with_reducible apply ce_m | with_reducible apply pk_m | with_reducible apply run_m | with_reducible apply zer_m | with_reducible apply halt_m | with_reducible apply load_m | with_reducible apply r5_m | with_reducible apply r4_m | with_reducible apply r8_m | with_reducible apply r9_m | with_reducible apply r10_m | with_reducible apply r12_m | with_reducible apply r13_m | with_reducible apply r14_m | split))
theorem grant_m (h : Made W x o) : Made W x (grant x o) := by unfold grant; made
/-- what one look (record 12) keeps, all the looks of `empty` keep -/
theorem empty_ind {x : List UInt8} {P : List UInt8 → Prop} (step : ∀ (a : UInt64) (o : List UInt8), (a = 0 ∨ a = 1) → P o → P (rcd x 12 a 0 0 o)) {o : List UInt8} (h : P o) : P (empty x o) := by
  have all : ∀ (n : Nat) (o : List UInt8), P o → P (looks n x o) := fun n => by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact fun o h => ih _ (step 0 o (.inl rfl) h)
  exact all 255 _ (step 1 o (.inr rfl) h)
theorem empty_m (h : Made W x o) : Made W x (empty x o) := empty_ind (fun _ _ _ h => r12_m _ _ _ h) h
theorem settled_m (h : Made W x o) : Made W x (settled x o) := by unfold settled; refine prompt_m (empty_m ?_); made
theorem note_m (h : Made W x o) : Made W x (note x o) := by unfold note; made
theorem limits_m (h : Made W x o) : Made W x (limits x o) := by
  unfold limits; split
  · extract_lets l z; split
    · refine prompt_m (note_m ?_); refine say_m _ _ _ ?_; refine cp_m _ _ _ ?_; refine ce_m _ _ ?_; refine ce_m _ _ ?_; exact h
    · exact halt_m (say_m _ _ _ h)
  · exact halt_m (say_m _ _ _ h)
theorem begin_m (i n) (h : Made W x o) : Made W x (begin' x i n o) := by unfold begin'; made
theorem key_m (h : Made W x o) : Made W x (key x o) := by unfold key; dsimp only; made
theorem name_m (p) (h : Made W x o) : Made W x (name x p o) := by unfold name; dsimp only; split <;> made
theorem rights_m (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), Made W x o → Made W x (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o h; unfold rights; made
  | succ n ih => intro p r w o h; unfold rights; dsimp only; split
                 · repeat' split
                   all_goals first | with_reducible exact bad_m _ h | with_reducible exact ih _ _ _ _ (pk_m _ _ (pk_m _ _ h))
                 · exact name_m _ (pk_m _ _ (pk_m _ _ h))
theorem front_m (h : Made W x o) : Made W x (front x o) := by unfold front; exact rights_m _ _ _ _ _ (ce_m _ _ h)
theorem again_m (h : Made W x o) : Made W x (again x o) := by unfold again; split; exact front_m h; exact halt_m h
theorem line_m (h : Made W x o) : Made W x (line x o) := by unfold line; made
theorem fat_m (h : Made W x o) : Made W x (fat x o) := by unfold fat; dsimp only; have h' := empty_m h; made
theorem more_m (h : Made W x o) : Made W x (more x o) := by unfold more; dsimp only; made
theorem file_m (n : Nat) : ∀ (p s j a e : UInt64) (o : List UInt8), Made W x o → Made W x (file n x p s j a e o) := by
  induction n with
  | zero => intro p s j a e o h; unfold file; exact h
  | succ n ih => intro p s j a e o h; unfold file; split
                 · split
                   · exact ih _ _ _ _ _ _ h
                   · exact ih _ _ _ _ _ _ (cp_m _ _ _ (load_m _ h))
                 · exact h
theorem early_m (h : Made W x o) : Made W x (early x o) := by unfold early; refine empty_m ?_; made
theorem program_m (h : Made W x o) : Made W x (program x o) := by unfold program; split; exact halt_m h; exact begin_m _ _ (ce_m _ _ (ce_m _ _ (cp_m _ _ _ (file_m _ _ _ _ _ _ _ (zer_m _ _ (early_m h))))))
theorem answer_m (r) (h : Made W x o) : Made W x (answer x r o) := by unfold answer; made
theorem told_m (h : Made W x o) : Made W x (told x o) := by unfold told; made
theorem over_m (s) (h : Made W x o) : Made W x (over x s o) := by unfold over; dsimp only; made
theorem store_m (w : W) (h : Made W x o) (k : rg x 0 = 2) (m : may 9 x 848 (l8 x 712) (rg x 7) = 1) : Made W x (store x (rg x 7) o) := rcd_m (by decide) (fun _ => ⟨w, rfl, rfl, rfl, k, may_of 9 _ _ _ _ m⟩) h
/-- where a kept key lies: in one of the cells 32 to 39 -/
theorem slot (n : UInt64) : (32 ≤ (32 + n % 8).toNat) ∧ ((32 + n % 8).toNat ≤ 39) := by
  rw [UInt64.toNat_add, UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
theorem take_m (h : Made W x o) : Made W x (take x o) := by unfold take; dsimp only; made
theorem gives_m (k) (h : Made W x o) : Made W x (hand x k o) := by unfold hand; made
theorem waits_m (h : Made W x o) : Made W x (waits x o) := by
  unfold waits; dsimp only; split
  · exact answer_m _ h
  split
  · exact answer_m _ h
  split
  · exact gives_m _ (ce_m _ _ (ce_m _ _ (take_m h)))
  split
  · exact gives_m _ h
  split
  · exact answer_m _ (ce_m _ _ h)
  · exact nxt_m _ _ _ (r12_m _ _ _ (ce_m _ _ h))
theorem asks_m (w : W) (h : Made W x o) : Made W x (asks x o) := by
  unfold asks; dsimp only; split
  · exact over_m _ h
  split
  · split
    · exact told_m (cp_m _ _ _ (fetch_m _ h))
    · exact answer_m _ h
  split
  · rename_i k; split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c; exact told_m (store_m w (cp_m _ _ _ h) (by simpa using k) c.2)
    · exact answer_m _ h
  split
  · split
    · exact answer_m _ (raw_m _ _ _ h)
    · exact answer_m _ h
  split
  · split
    · made
    · exact answer_m _ h
  split
  · split
    · exact answer_m _ h
    · exact told_m (r14_m _ _ _ h)
  · exact answer_m _ h
theorem child_m (h : Made W x o) : Made W x (child x o) := by
  unfold child; dsimp only; split
  · exact begin_m _ _ (pk_m _ _ (cp_m _ _ _ (cp_m _ _ _ (cp_m _ _ _ (zer_m _ _ h)))))
  · exact answer_m _ h
theorem left_m (w : W) (h : Made W x o) : Made W x (left x o) := by
  have q : Made W x (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by made
  unfold left; dsimp only; split
  · exact halt_m h
  split
  · exact go_m _ h
  split
  · exact over_m _ (say_m _ _ _ h)
  split
  · apply quit_m; split
    · exact q
    · exact r10_m _ _ _ q
  split
  · exact nxt_m _ _ _ (r12_m _ _ _ (r10_m _ _ _ q))
  split
  · exact nxt_m _ _ _ (r12_m _ _ _ (ce_m _ _ (ce_m _ _ q)))
  · exact asks_m w q
theorem resume_m (h : Made W x o) : Made W x (resume x o) := by unfold resume; split; exact quit_m _ h; exact go_m _ (take_m h)
theorem tables_m (i) (h : Made W x o) : Made W x (tables x i o) := by unfold tables; dsimp only; made
theorem disk_m (i) (h : Made W x o) : Made W x (disk x i o) := by unfold disk; made
theorem made_m (h : Made W x o) : Made W x (made x o) := by
  unfold made; dsimp only; split
  · exact halt_m h
  split
  · exact tables_m _ (cp_m _ _ _ h)
  · made
theorem gates_m (h : Made W x o) : Made W x (gates x o) := by unfold gates; made
theorem dev_m (h : Made W x o) : Made W x (dev x o) := by
  unfold dev; split
  · made
  · exact disk_m _ h
theorem mark_m (h : Made W x o) : Made W x (mark x o) := by
  unfold mark; dsimp only; split
  · made
  · exact disk_m _ h
end
theorem ite_m {x a b : List UInt8} {c : Prop} [Decidable c] (h : Made W x a) (k : Made W x b) : Made W x (if c then a else b) := by split <;> assumption
/-- the phases in which a process has just asked -/
def Asking (x : List UInt8) : Prop := (g x 4 = 8) ∨ (g x 4 = 12)
theorem ite_w {x a b : List UInt8} {c : Prop} [Decidable c] (h : c → Made W x a) (k : Made W x b) : Made W x (if c then a else b) := by
  split
  · rename_i e; exact h e
  · exact k
theorem m_made (x : List UInt8) : Made (Asking x) x (m x) := by
  have h := nil_m (W := Asking x) x; unfold m; dsimp only
  refine ite_w (fun e => left_m (Or.inl (beq_iff_eq.1 e)) h) (ite_w (fun _ => resume_m h) (ite_w (fun e => ite_m (quit_m _ h) (ite_m (waits_m h) (asks_m (Or.inr (beq_iff_eq.1 e)) (take_m h)))) ?_))
  repeat' (first | with_reducible exact bad_m _ h | with_reducible exact child_m h | with_reducible exact key_m h | with_reducible exact line_m h | with_reducible exact again_m h | with_reducible exact fat_m h | with_reducible exact more_m h | with_reducible exact program_m h | with_reducible exact nxt_m _ _ _ (cp_m _ _ _ h) | with_reducible exact tables_m _ h | with_reducible exact made_m h | with_reducible exact gates_m h | with_reducible exact dev_m h | with_reducible exact mark_m h | with_reducible exact disk_m _ h | with_reducible exact grant_m h | with_reducible exact settled_m h | with_reducible exact limits_m h | with_reducible exact halt_m h | with_reducible apply ite_m)
/-! ## What the base reads in the output -/
/-- number `j` (0 to 3) of record `n`, as the base reads it -/
def field (o : List UInt8) (n j : Nat) : Nat := let b := fun i => (o.getD (16 * n + 4 * j + i) 0).toNat; b 0 + 256 * b 1 + 65536 * b 2 + 16777216 * b 3
theorem enc_length (r : Rec) : (enc r).length = 16 := by simp [enc, rcd, w4, put]
theorem word (a : UInt64) : a.toUInt8.toNat + 256 * (a >>> 8).toUInt8.toNat + 65536 * (a >>> 16).toUInt8.toNat + 16777216 * (a >>> 24).toUInt8.toNat = a.toNat % 4294967296 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]; omega
theorem field_at (l : List Rec) : ∀ (n : Nat) (h : n < l.length), (field (l.flatMap enc) n 0 = l[n].2.1.toNat % 4294967296) ∧ (field (l.flatMap enc) n 1 = l[n].2.2.1.toNat % 4294967296) ∧ (field (l.flatMap enc) n 2 = l[n].2.2.2.toNat % 4294967296) ∧ (field (l.flatMap enc) n 3 = l[n].1.toNat % 4294967296) := by
  induction l with
  | nil => intro n h; simp at h
  | cons r l ih =>
    intro n h; cases n with
    | zero => simp only [field, List.flatMap_cons, enc, rcd, w4, put, List.nil_append, List.cons_append, List.getElem_cons_zero]; refine ⟨?_, ?_, ?_, ?_⟩ <;> exact word _
    | succ n =>
      have q : ∀ j, j < 4 → field ((r :: l).flatMap enc) (n + 1) j = field (l.flatMap enc) n j := by
        intro j hj; simp only [field, List.flatMap_cons]
        have e : ∀ i, (enc r ++ l.flatMap enc).getD (16 * (n + 1) + 4 * j + i) 0 = (l.flatMap enc).getD (16 * n + 4 * j + i) 0 := by
          intro i; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [enc_length]; omega), enc_length, show 16 * (n + 1) + 4 * j + i - 16 = 16 * n + 4 * j + i by omega]
        simp only [e]
      rw [q 0 (by omega), q 1 (by omega), q 2 (by omega), q 3 (by omega)]; exact ih n (by simpa using h)
/-- **Whatever the input is: if record `n` of the output is an order to write (6), then the process that runs has asked for this (rax = 2), the block is the one in its rdi, it has the right to write it, and the disk is ours.** -/
theorem only_with_a_right (x : List UInt8) (n : Nat) (h : 16 * n < (m x).length) (k : field (m x) n 3 = 6) :
    (Asking x) ∧ (rg x 0 = 2) ∧ (field (m x) n 1 + 4294967296 * field (m x) n 2 = (rg x 7).toNat) ∧ (Sandbox.may (rights' x).write (rg x 7).toNat) ∧ (field (m x) n 0 = (g x 9).toNat % 4294967296) := by
  obtain ⟨l, e, hl⟩ := m_made x; rw [e] at h k ⊢
  have len : ∀ l : List Rec, (l.flatMap enc).length = 16 * l.length := by intro l; induction l with | nil => rfl | cons r l ih => rw [List.flatMap_cons, List.length_append, enc_length, ih, List.length_cons]; omega
  rw [len] at h; have hn : n < l.length := by omega
  obtain ⟨f0, f1, f2, f3⟩ := field_at l n hn; obtain ⟨s, f⟩ := hl _ (List.getElem_mem hn)
  have k6 : l[n].1 = 6 := UInt64.toNat_inj.1 (by rw [f3] at k; simp only [UInt64.reduceToNat]; omega)
  obtain ⟨w, a, b, c, d, r⟩ := f k6; refine ⟨w, d, ?_, r, by rw [f0, a]⟩
  rw [f1, f2, b, c, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := (rg x 7).toNat_lt; omega
/-! ## The answers are those of `serve` -/
/-- the process in the input is number `who` of the world -/
def At (x : List UInt8) (w : Sandbox.World) (who : Nat) : Prop := (w.procs[who]? = some (rights' x)) ∧ ((l8 x 704).toNat ≤ 8) ∧ ((l8 x 712).toNat ≤ 8)
theorem both {p r : UInt64} (h : p ≠ 0) (k : r = 1) : (p != 0 && r == 1) = true := by simp [h, k]
theorem and_r {p r : UInt64} (h : (p != 0 && r == 1) = true) : r = 1 := by simp at h; exact h.2
/-- `no` for the answer `refused`, else `yes` -/
def answered (a : Sandbox.Answer) (yes no : List UInt8) : List UInt8 := match a with | .refused => no | _ => yes
theorem pick {yes no : List UInt8} {c d : Prop} [Decidable c] [Decidable d] (h : d ↔ c) {w u : Sandbox.World} {a : Sandbox.Answer} (ha : answered a yes no = yes) :
    (if d then yes else no) = answered (if c then (w, a) else (u, Sandbox.Answer.refused)).2 yes no := by
  by_cases q : c
  · rw [if_pos q, if_pos (h.2 q)]; exact ha.symm
  · rw [if_neg q, if_neg (mt h.1 q)]; rfl
/-- the memory is its own: then the reason is the other one -/
theorem no_own {p e : UInt64} (h : p ≠ 0) : no p e = 0 - e := by unfold no; rw [if_neg (by simpa using h)]
theorem asks_1 (x o : List UInt8) (k : rg x 0 = 1) : asks x o = if (spot x (g x 14) (rg x 6) 512 1 != 0 && may 9 x 720 (l8 x 704) (rg x 7) == 1) = true then told x (cp x (bLK x) (spot x (g x 14) (rg x 6) 512 1) 512 (fetch x (rg x 7) o)) else answer x (no (spot x (g x 14) (rg x 6) 512 1) 13) o := by
  delta asks; extract_lets i r a b; rw [show (r == 0) = false from by rw [show r = 1 from k]; decide, if_neg Bool.false_ne_true, if_pos (by rw [show r = 1 from k]; decide)]
theorem asks_2 (x o : List UInt8) (k : rg x 0 = 2) : asks x o = if (spot x (g x 14) (rg x 6) 512 0 != 0 && may 9 x 848 (l8 x 712) (rg x 7) == 1) = true then told x (store x (rg x 7) (cp x (spot x (g x 14) (rg x 6) 512 0) (bLK x) 512 o)) else answer x (no (spot x (g x 14) (rg x 6) 512 0) 13) o := by
  delta asks; extract_lets i r a b; rw [show (r == 0) = false from by rw [show r = 2 from k]; decide, if_neg Bool.false_ne_true, if_neg (by rw [show r = 2 from k]; decide), if_pos (by rw [show r = 2 from k]; decide)]
/-- request 1, and the address is in its own memory: the block goes there exactly if `serve` gives the data; else the answer is -13, as Linux has it for a missing right (EACCES) -/
theorem reads (x o : List UInt8) (w : Sandbox.World) (who : Nat) (h : At x w who) (k : rg x 0 = 1) (p : spot x (g x 14) (rg x 6) 512 1 ≠ 0) :
    asks x o = answered (Sandbox.serve w who (.read (rg x 7).toNat)).2 (told x (cp x (bLK x) (spot x (g x 14) (rg x 6) 512 1) 512 (fetch x (rg x 7) o))) (answer x (0 - 13) o) := by
  have e := may_iff x 720 (l8 x 704) (rg x 7) (by have := h.2.1; omega)
  rw [asks_1 x o k, no_own p, show Sandbox.serve w who (.read (rg x 7).toNat) = if Sandbox.may (rights' x).read (rg x 7).toNat then (w, .data (w.disk (rg x 7).toNat)) else (w, .refused) by unfold Sandbox.serve; rw [h.1]]
  exact pick ⟨fun q => e.1 (and_r q), fun q => both p (e.2 q)⟩ rfl
/-- request 2: the block is written exactly if `serve` says yes; else -13 -/
theorem writes (x o : List UInt8) (w : Sandbox.World) (who : Nat) (d : Sandbox.Block) (h : At x w who) (k : rg x 0 = 2) (p : spot x (g x 14) (rg x 6) 512 0 ≠ 0) :
    asks x o = answered (Sandbox.serve w who (.write (rg x 7).toNat d)).2 (told x (store x (rg x 7) (cp x (spot x (g x 14) (rg x 6) 512 0) (bLK x) 512 o))) (answer x (0 - 13) o) := by
  have e := may_iff x 848 (l8 x 712) (rg x 7) (by have := h.2.2; omega)
  rw [asks_2 x o k, no_own p, show Sandbox.serve w who (.write (rg x 7).toNat d) = if Sandbox.may (rights' x).write (rg x 7).toNat then ({ w with disk := fun c => if c = (rg x 7).toNat then d else w.disk c }, .ok) else (w, .refused) by unfold Sandbox.serve; rw [h.1]]
  exact pick ⟨fun q => e.1 (and_r q), fun q => both p (e.2 q)⟩ rfl
/-- the rights that the starter wants to give -/
def wanted (x : List UInt8) : Rights := ⟨spaces (l8 x 1016).toNat x 1032, spaces (l8 x 1024).toNat x 1160, decide ((l8 x 1288).toNat % 2 = 1), false, decide ((l8 x 1288).toNat / 2 % 2 = 1)⟩
/-- the rest of what `child` looks at: addresses, lengths, at most 8 rights of each kind, no other bits in the word of the rights -/
def Sound (x : List UInt8) : Prop := (g x 14 < 3) ∧ (spot x (g x 14) (l8 x 984) (l8 x 992) 0 ≠ 0) ∧ (spot x (g x 14) (l8 x 1000) (l8 x 1008) 0 ≠ 0) ∧ (l8 x 992 ≤ 0x1FF000) ∧ (l8 x 1008 ≤ 0x100000) ∧ (l8 x 1016 ≤ 8) ∧ (l8 x 1024 ≤ 8) ∧ ((l8 x 1288).toNat ≤ 3)
theorem spaces_none {n : Nat} {x : List UInt8} {p : UInt64} : (spaces n x p = []) ↔ (n = 0) := by cases n <;> simp [spaces]
/-- **`mayGive` is the rule for the other rights**: with the look at the spaces it says what `serve` says -/
theorem gives_iff (x : List UInt8) (w : (l8 x 1288).toNat ≤ 3) : (((wanted x).within (rights' x)) ∧ (mayGive x = 1)) ↔ (((rights' x).share = true) ∧ ((wanted x).partOf (rights' x))) ∨ ((wanted x).nothing) := by
  have n0 : ¬ (3 : UInt64) < l8 x 1288 := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; simp only [UInt64.reduceToNat] at this; omega
  have z : ∀ (y : UInt64), (y = 0) ↔ (y.toNat = 0) := fun y => ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
  have s : ((l8 x 976 / 2 % 2 == 1) = true) ↔ ((l8 x 976).toNat / 2 % 2 = 1) := by rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have k : (l8 x 1288 % 2 ≤ l8 x 976 % 2) ↔ ((l8 x 1288).toNat % 2 ≤ (l8 x 976).toNat % 2) := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod, UInt64.toNat_mod]; rfl
  unfold mayGive; rw [if_neg n0]
  by_cases c : (l8 x 976).toNat / 2 % 2 = 1
  · rw [if_pos (s.2 c)]
    have sh : (rights' x).share = true := by unfold rights'; simp [c]
    constructor
    · rintro ⟨a, b⟩; refine .inl ⟨sh, a, fun q => ?_, fun q => absurd q (by unfold wanted; simp)⟩
      split at b
      · rename_i l; have l := k.1 l; unfold wanted at q; unfold rights'; simp only [decide_eq_true_eq] at q ⊢; omega
      · exact absurd b (by decide)
    · intro h; have p : (wanted x).partOf (rights' x) := h.elim (·.2) Sandbox.nothing_part
      refine ⟨p.1, if_pos (k.2 ?_)⟩
      have q := p.2.1; unfold wanted rights' at q; simp only [decide_eq_true_eq] at q; omega
  · rw [if_neg (mt s.1 c)]
    have sh : ¬ (rights' x).share = true := by unfold rights'; simp [c]
    have t : ((l8 x 1288 == 0 && l8 x 1016 == 0 && l8 x 1024 == 0) = true) ↔ ((wanted x).nothing) := by
      simp only [Bool.and_eq_true, beq_iff_eq, z]; unfold Sandbox.Rights.nothing wanted; simp only [spaces_none, decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨b, c, by omega, trivial, by omega⟩
      · rintro ⟨b, c, a1, _, a2⟩; exact ⟨⟨by omega, b⟩, c⟩
    constructor
    · rintro ⟨_, b⟩; split at b
      · rename_i q; exact .inr (t.1 q)
      · exact absurd b (by decide)
    · intro h; have q := h.resolve_left fun h => sh h.1; exact ⟨(Sandbox.nothing_part q).1, if_pos (t.2 q)⟩
/-- request 4: another process begins exactly if `serve` says yes; else -13 -/
theorem starts (x o : List UInt8) (w : Sandbox.World) (who : Nat) (h : At x w who) (s : Sound x) :
    child x o = answered (Sandbox.serve w who (.start (wanted x))).2 (begin' x (g x 14 + 1) (l8 x 1008) (pk x (pRC x (g x 14 + 1) + 1296) (l8 x 1288) (cp x (pRC x (g x 14) + 1336) (pRC x (g x 14 + 1) + 1024) 272 (cp x (spot x (g x 14) (l8 x 1000) (l8 x 1008) 0) (mEM x (g x 14 + 1) + 0x200000) (l8 x 1008)
          (cp x (spot x (g x 14) (l8 x 984) (l8 x 992) 0) (mEM x (g x 14 + 1)) (l8 x 992) (zer x (mEM x (g x 14 + 1)) 0x4000000 o)))))) (answer x (0 - 13) o) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := s; have n5 := UInt64.le_iff_toNat_le.1 s5; have n6 := UInt64.le_iff_toNat_le.1 s6; simp only [UInt64.reduceToNat] at n5 n6
  have e := part_iff 9 x 720 (l8 x 704) 1032 (l8 x 1016) (by have := h.2.1; omega) (by omega); have f := part_iff 9 x 848 (l8 x 712) 1160 (l8 x 1024) (by have := h.2.2; omega) (by omega)
  have g' := gives_iff x s7
  rw [show Sandbox.serve w who (.start (wanted x)) = if (((rights' x).share = true) ∧ ((wanted x).partOf (rights' x))) ∨ ((wanted x).nothing) then ({ w with procs := w.procs ++ [wanted x] }, .ok) else (w, .refused) by unfold Sandbox.serve; rw [h.1]]
  delta child; extract_lets i c n p q
  have why : (if c ≤ 0x1FF000 && n ≤ 0x100000 && l8 x 1016 ≤ 8 && l8 x 1024 ≤ 8 then (if p == 0 then 0 - 14 else no q 13) else 0 - 7) = (0 - 13 : UInt64) := by
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨s3, s4⟩, s5⟩, s6⟩), if_neg (by simpa using s1)]; exact no_own s2
  rw [why]
  refine pick ⟨fun q => ?_, fun q => ?_⟩ rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at q; exact g'.1 ⟨⟨e.1 q.1.1.2, f.1 q.1.2⟩, q.2⟩
  · have q := g'.2 q; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, e.2 q.1.1⟩, f.2 q.1.2⟩, q.2⟩
/-! ## What is typed -/
/-- what was typed, and the limits of the disk, in the input of `grant` -/
def typed (x : List UInt8) : Rights := ⟨spaces (l8 x 512).toNat x 528, spaces (l8 x 520).toNat x 656, false, false, false⟩
def limit (x : List UInt8) : Rights := ⟨spaces (l8 x 784).toNat x 800, spaces (l8 x 792).toNat x 928, false, false, false⟩
/-- the rights that were typed become those of process 0 only if they are within the limits, and those to write are whole physical sectors -/
theorem grants (x o : List UInt8) (h1 : (l8 x 784).toNat ≤ 8) (h2 : (l8 x 792).toNat ≤ 8) :
    grant x o = if (l8 x 512 ≤ 8) ∧ (l8 x 520 ≤ 8) ∧ ((typed x).within (limit x)) then
      (if whole 9 x 656 (l8 x 520) (g x 26) (g x 27) == 1 then ask x 12 (pk x (pRC x 0 + 1296) (g x 28) (cp x (nEW x) (pRC x 0 + 1024) 272 o)) else prompt x (say x 21 (g x 27) 12 o)) else bad x 7 o := by
  have key : ∀ {yes no : List UInt8} {c d : Prop} [Decidable c] [Decidable d], (c ↔ d) → (if c then yes else no) = (if d then yes else no) := by
    intro yes no c d _ _ e; by_cases q : c
    · rw [if_pos q, if_pos (e.1 q)]
    · rw [if_neg q, if_neg (mt e.2 q)]
  delta grant; refine key ?_; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; have a' := UInt64.le_iff_toNat_le.1 a; have b' := UInt64.le_iff_toNat_le.1 b; simp only [UInt64.reduceToNat] at a' b'
    exact ⟨a, b, (part_iff 9 x 800 (l8 x 784) 528 (l8 x 512) (by omega) (by omega)).1 c, (part_iff 9 x 928 (l8 x 792) 656 (l8 x 520) (by omega) (by omega)).1 d⟩
  · rintro ⟨a, b, c, d⟩; have a' := UInt64.le_iff_toNat_le.1 a; have b' := UInt64.le_iff_toNat_le.1 b; simp only [UInt64.reduceToNat] at a' b'
    exact ⟨⟨⟨a, b⟩, (part_iff 9 x 800 (l8 x 784) 528 (l8 x 512) (by omega) (by omega)).2 c⟩, (part_iff 9 x 928 (l8 x 792) 656 (l8 x 520) (by omega) (by omega)).2 d⟩
end Sys
