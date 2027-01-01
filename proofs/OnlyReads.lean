-- SPDX-License-Identifier: GPL-2.0-only
import Starts
/-! # Which blocks are read while a program is loaded
`found_reads`: from state 17 up to the start of the program `sys` tells the base to read only sectors of partition 1 of our disk, whatever the typed rights are; and to write none. -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
/-- the output `o` is records, and each that reads or writes a block (4, 15, 6) reads one, on our disk, of which `P` holds -/
def Asks4 (x : List UInt8) (P : Nat → Prop) (o : List UInt8) : Prop := ∃ (l : List Rec), (o = l.flatMap enc) ∧ (∀ r ∈ l, (r.1.toNat < 256) ∧ (r.1 ≠ 6) ∧ ((r.1 = 4 ∨ r.1 = 15) → (r.2.1 = g x 9) ∧ (r.2.2.2 = r.2.2.1 >>> 32) ∧ (P r.2.2.1.toNat)))
section
variable {x o : List UInt8} {P : Nat → Prop}
theorem nil_4 : Asks4 x P [] := ⟨[], rfl, by simp⟩
theorem snoc_4 {k a b c : UInt64} (h : Asks4 x P o) (q : (k.toNat < 256) ∧ (k ≠ 6) ∧ ((k = 4 ∨ k = 15) → (a = g x 9) ∧ (c = b >>> 32) ∧ (P b.toNat))) : Asks4 x P (rcd x k a b c o) := by
  obtain ⟨l, rfl, hl⟩ := h; refine ⟨l ++ [(k, a, b, c)], by simp [rcd_eq], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with h | h
  · exact hl r h
  · rw [List.mem_singleton.mp h]; exact q
theorem other_4 {k a b c : UInt64} (h : Asks4 x P o) (hk : (k.toNat < 256) ∧ (k ≠ 6) ∧ (k ≠ 4) ∧ (k ≠ 15) := by decide) : Asks4 x P (rcd x k a b c o) := snoc_4 h ⟨hk.1, hk.2.1, fun e => (Or.elim e hk.2.2.1 hk.2.2.2).elim⟩
theorem load_4 {b : UInt64} (h : Asks4 x P o) (p : P b.toNat) : Asks4 x P (load x b o) := snoc_4 h ⟨by decide, by decide, fun _ => ⟨rfl, rfl, p⟩⟩
theorem nxt_4 {f a n : UInt64} (h : Asks4 x P o) : Asks4 x P (nxt x f a n o) := other_4 (other_4 (other_4 (other_4 h)))
theorem prompt_4 (h : Asks4 x P o) : Asks4 x P (prompt x o) := by
  unfold prompt clean say; exact nxt_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 (other_4 h)))))))))))))
theorem bad_4 {k : UInt64} (h : Asks4 x P o) : Asks4 x P (bad x k o) := prompt_4 (other_4 (other_4 (other_4 (other_4 h))))
theorem ask_4 {n : UInt64} (h : Asks4 x P o) : Asks4 x P (ask x n o) := nxt_4 (other_4 (other_4 (other_4 h)))
end
/-- block `b` lies in partition 1, which begins at `A` and has `N` blocks -/
def In1 (A N b : Nat) : Prop := (A ≤ b) ∧ (b < A + N)
section
variable {s : State} {r : Mem} {D : Nat → List UInt8} {x : List UInt8} {f : List UInt8}
theorem file_4 {A N : Nat} (tn : Fat.total D ≤ N) (c17 : (g x 17).toNat = A) (part : A < 4294967296) {per : Nat} (p0 : 0 < per) (p1 : (rd x 513).toNat = per) (tot : Fat.total D ≤ 4294967296) (hf : f.length ≤ 1048576) (n : Nat) :
    ∀ (p q j : UInt64) (k : Nat) (l : List Nat) (o : List UInt8), k ≤ f.length + 511 → (∀ (i : Nat) (h : i < l.length), (b4 x (p + 4 * UInt64.ofNat i)).toNat = l[i]) → (∀ c ∈ l, c + per ≤ Fat.total D) → (j.toNat = 0 ∨ q.toNat + j.toNat ≤ Fat.total D) →
      f.length ≤ k + (j.toNat + l.length * per) * 512 → Asks4 x (In1 A N) o → Asks4 x (In1 A N) (file n x p q j (0x2000000 + UInt64.ofNat k) (0x2000000 + UInt64.ofNat f.length) o) := by
  have num : ∀ (i : Nat), i ≤ 1049600 → (0x2000000 + UInt64.ofNat i).toNat = 33554432 + i := fun i hi => by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
  induction n with
  | zero => intro p q j k l o _ _ _ _ _ h; exact h
  | succ n ih =>
    intro p q j k l o hk hl hc hj hm h
    unfold file; by_cases c : k < f.length
    case neg => rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, num _ (by omega), num _ (by omega)]; omega)]; exact h
    rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, num _ (by omega), num _ (by omega)]; omega)]
    by_cases j0 : j.toNat = 0
    · rw [if_pos (beq_iff_eq.2 (UInt64.toNat_inj.1 j0))]
      cases l with
      | nil => rw [j0] at hm; simp at hm; omega
      | cons c0 l =>
        have e0 : (b4 x p).toNat = c0 := by have := hl 0 (by simp); rwa [show p + 4 * UInt64.ofNat 0 = p by apply UInt64.toNat_inj.1; simp] at this
        refine ih (p + 4) (b4 x p) (rd x 513) k l o hk (fun i hi => ?_) (fun c hc' => hc c (by simp [hc'])) (.inr (by rw [e0, p1]; exact hc c0 (by simp))) ?_ h
        · have := hl (i + 1) (by simpa using hi); rw [List.getElem_cons_succ] at this; rw [← this]; congr 2
          apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
        · rw [p1]; rw [j0, List.length_cons, Nat.succ_mul] at hm; omega
    · rw [if_neg (by rw [beq_iff_eq]; intro e; exact j0 (congrArg _ e))]
      have jt : q.toNat + j.toNat ≤ Fat.total D := hj.resolve_left j0
      have q1 : (q + 1).toNat = q.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have j1 : (j - 1).toNat = j.toNat - 1 := by have := j.toNat_lt; rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega
      rw [show 0x2000000 + UInt64.ofNat k + 512 = 0x2000000 + UInt64.ofNat (k + 512) by apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega]
      refine ih p (q + 1) (j - 1) (k + 512) l _ (by omega) hl hc (.inr (by rw [q1, j1]; omega)) ?_ (other_4 (load_4 h (by unfold In1; rw [UInt64.toNat_add, c17]; omega)))
      rw [j1]; rw [show j.toNat = (j.toNat - 1) + 1 by omega] at hm; generalize l.length * per = z at *; omega
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D0 : Nat → Nat → List UInt8} {d : Nat} {a : List UInt8} {read : List Nat}
theorem grant_4 {P : Nat → Prop} : Asks4 x P (grant x []) := by
  unfold grant; split
  · split
    · exact ask_4 (other_4 (other_4 nil_4))
    · exact prompt_4 (other_4 (other_4 (other_4 (other_4 nil_4))))
  · exact bad_4 nil_4
theorem early_4 {P : Nat → Prop} : Asks4 x P (early x []) := by
  unfold early; split
  · exact empty_ind (fun _ _ _ h => other_4 h) nil_4
  · refine empty_ind (fun _ _ _ h => other_4 h) ?_; unfold say; exact other_4 (other_4 (other_4 (other_4 nil_4)))
theorem fat_4 {P : Nat → Prop} (h : rd x 512 = 1 → (b4 x 513).toNat < (g x 22).toNat → P (g x 17 + b4 x 513).toNat) : Asks4 x P (fat x []) := by
  unfold fat; dsimp only; split
  · exact bad_4 nil_4
  split
  · rename_i e; split
    · exact bad_4 nil_4
    · rename_i q; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, not_or, UInt64.le_iff_toNat_le] at q
      exact nxt_4 (load_4 (other_4 nil_4) (h (eq_of_beq e) (by omega)))
  split
  · exact bad_4 nil_4
  split
  · exact bad_4 nil_4
  · exact nxt_4 (empty_ind (fun _ _ _ h => other_4 h) nil_4)
theorem more_4 {P : Nat → Prop} : Asks4 x P (more x []) := by
  unfold more; dsimp only; split
  · exact bad_4 nil_4
  split
  · exact other_4 nil_4
  · exact ask_4 (other_4 (other_4 nil_4))
/-- **state 9** -/
theorem program_4 (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512) (part : n8 r (CEL + 136) < 4294967296) (ha : a.length = 11) (hr : ∀ q ∈ read, q < 4294967296) (few : read.length ≤ 1939)
    (H : Known r (Fat.ask D [a] read) s) (hf : Fat.file D [a] = some f) (small : f.length ≤ 1048576) {N : Nat} (tn : Fat.total D ≤ N) : Asks4 s.next (In1 (n8 r (CEL + 136)) N) (m s.next) := by
  have c17 : (g s.next 17).toNat = n8 r (CEL + 136) := (cell G 17 (by decide)).trans (show n8 s.mem (CEL + 136) = _ from n8_congr fun j hj => H.rest _ (by unfold Stay CEL; omega))
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  obtain ⟨per, l, p0, pe, b, cl, long, la, _⟩ := known_list hD ha hr few H hf
  rw [m_9 ((cell G 4 (by decide)).trans H.phase)]; unfold program; split
  · exact other_4 nil_4
  · have m2 : mEM s.next 0 + b4 s.next 514 = 0x2000000 + UInt64.ofNat f.length := by rw [mem0]; congr 1; apply UInt64.toNat_inj.1; rw [b, UInt64.toNat_ofNat']; omega
    rw [m2, show mEM s.next 0 = 0x2000000 + UInt64.ofNat 0 by rw [mem0]; rfl]
    have h1 := file_4 (x := s.next) (f := f) tn c17 part p0 pe (Nat.le_of_lt tot) small 8192 518 0 0 0 l (zer s.next (0x2000000 + UInt64.ofNat 0) 0x4000000 (early s.next [])) (Nat.zero_le _) la cl (.inl rfl) (by rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, Nat.zero_add, Nat.mul_assoc]; exact long) (other_4 early_4)
    unfold begin' go reg ce pk cp; refine nxt_4 (other_4 ?_)
    iterate 16 refine other_4 ?_
    exact h1
/-- **state 5** -/
theorem asked_4 (G : Good E Z L D0 d s) (hD : ∀ (q : Nat), (D q).length = 512) (part : n8 r (CEL + 136) < 4294967296) (ha : a.length = 11) (hr : ∀ q ∈ read, q < 4294967296) (few : read.length ≤ 1939) (H : Asked' r (Fat.ask D [a] read) s) :
    Asks4 s.next (In1 (n8 r (CEL + 136)) (n8 r (CEL + 176))) (m s.next) := by
  have c22 : (g s.next 22).toNat = n8 r (CEL + 176) := (cell G 22 (by decide)).trans (show n8 s.mem (CEL + 176) = _ from n8_congr fun j hj => H.ques.rest _ (by unfold Stay CEL; omega))
  have c17 : (g s.next 17).toNat = n8 r (CEL + 136) := (cell G 17 (by decide)).trans (show n8 s.mem (CEL + 136) = _ from n8_congr fun j hj => H.ques.rest _ (by unfold Stay CEL; omega))
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  rw [m_5 ((cell G 4 (by decide)).trans H.phase)]; refine fat_4 fun one lt => ?_
  have k0 : ∀ (b : UInt8) (l : List UInt8), Fat.m (Fat.ask D [a] read) = b :: l → rd s.next 512 = b.toUInt64 := fun b l e => by
    have h := H.seen 0 (by decide) (by rw [e]; simp); rw [e] at h; unfold rd; unfold look at h; exact congrArg _ h
  rcases Fat.answer D hD [a] (by simp) (by simpa using ha) (by simp) read hr (by rw [ask_len hD ha]; omega) with ⟨w, e, _, w2⟩ | ⟨e, _⟩ | ⟨per, size, l, e, _⟩
  · have b : (b4 s.next 513).toNat = w := b4_be (n := 1) (l := []) rfl (by omega) (by omega) fun i hi => by
      have h := H.seen (1 + i) (by omega) (by rw [e]; simp [Fat.be4]; omega); rw [e, ← Nat.add_assoc] at h; rw [h, Nat.add_comm 1 i, List.getD_cons_succ, List.append_nil]
    rw [b, c22] at lt; unfold In1; rw [UInt64.toNat_add, c17, b]; omega
  · rw [k0 _ _ e] at one; exact absurd one (by decide)
  · rw [k0 _ _ e] at one; exact absurd one (by decide)
/-- **Which blocks are read while a program is looked for and loaded**: `s` is in state 17, where the rights are given; `t`: any number of rounds later, as long as the prompt is not back. The records of the round that follows write no block, and read only blocks of partition 1 of our disk, as the table in block 0 says (`start`, `count` of `Ready'`). The typed rights do not matter. In the last of these rounds the program begins, and this is said of its records, too -/
theorem found_reads {t : State} (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (G : Good E False L D0 d s) (f : phase s = 17) (ha : a.length = 11) (hq : ∀ (i : Nat), i < 12 → s.mem (ASK + i) = (1 :: a).getD i 0) (part : n8 s.mem (CEL + 136) < 4294967296) (full : ∀ (b : Nat), (s.disk (d % 4294967296) b).length = 512) {n : Nat}
    (h : t = s ∨ Seeks n s t) (p3 : phase t ≠ 3) : Asks4 t.next (In1 (n8 s.mem (CEL + 136)) (n8 s.mem (CEL + 176))) (m t.next) := by
  rcases h with rfl | h
  · rw [m_17 ((cell G 4 (by decide)).trans f)]; exact grant_4
  obtain ⟨Gt, _, _, S⟩ := found hE G f ha hq part full h
  generalize hD' : (fun q => s.disk (d % 4294967296) (n8 s.mem (CEL + 136) + q)) = D at *
  have hD : ∀ (q : Nat), (D q).length = 512 := fun q => by rw [← hD']; exact full _
  have tot : Fat.total D < 2 ^ 32 := Fat.le_lt _ 4 _
  have e17 : n8 (given s.mem) (CEL + 136) = n8 s.mem (CEL + 136) := n8_congr fun j hj => given_off _ _ (by unfold CEL; omega)
  have e22 : n8 (given s.mem) (CEL + 176) = n8 s.mem (CEL + 176) := n8_congr fun j hj => given_off _ _ (by unfold CEL; omega)
  cases S with
  | rights p => exact absurd p p3
  | none _ _ p _ => exact absurd p p3
  | asked read _ _ few hr _ H => rw [← e17, ← e22]; exact asked_4 Gt hD (by rw [e17]; exact part) ha (fun q m => by have := hr q m; omega) (by omega) H
  | wanted read w _ _ _ _ _ _ H => rw [m_7 ((cell Gt 4 (by decide)).trans H.phase)]; exact more_4
  | known read f few hr h1 h2 _ tn H => rw [← e17, ← e22]; exact program_4 Gt hD (by rw [e17]; exact part) ha (fun q m => by have := hr q m; omega) (by omega) H h1 h2 tn
end
end Sys
