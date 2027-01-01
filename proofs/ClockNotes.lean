-- SPDX-License-Identifier: GPL-2.0-only
import Deals
/-! # Whose time has begun when
`sys` notes the clock at the first request of a command, and looks at it at each one. Here for a process that asks for a block to read, allowed or refused: behind the answer both notes are the clock of the first request. So a command in which no time goes by is never late. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table After State rcd cp pk ce go reg g rg cell kept spot asks answer no fetch BLK Mem Unmarked)
/-- both notes are `c` -/
def Begun (c : Nat) (m : Mem) : Prop := (n8 m (CEL + 120) = c) ∧ (n8 m (CEL + 128) = c)
section
variable {b s : State} {j c : Nat}
theorem Begun.keep {m m' : Mem} {a n : Nat} (q : Begun c m) (w : ∀ (i : Nat), (i < a ∨ a + n ≤ i) → m' i = m i) (o : CEL + 136 ≤ a ∨ a + n ≤ CEL + 120) : Begun c m' :=
  ⟨(Sys.n8_congr fun i hi => w _ (by omega)).trans q.1, (Sys.n8_congr fun i hi => w _ (by omega)).trans q.2⟩
/-- no time has gone by since: not late, and no need to look for a key, but for one that asks for a key -/
theorem early (n6 : kept s.mem j 0 ≠ 6) (h : (Unmarked s.mem) ∨ (Begun (kept s.mem j 22) s.mem)) : (¬ Late s.mem j) ∧ (¬ Due s.mem j) := by
  rcases h with h | ⟨h1, h2⟩
  · have e : n8 s.mem (CEL + 8 * 15) = 0 := h
    exact ⟨fun q => q.1 (by dsimp only; rw [e]; rfl), fun q => q.elim n6 fun q => q.1 (by dsimp only; rw [e]; rfl)⟩
  · have e1 : n8 s.mem (CEL + 8 * 15) = kept s.mem j 22 := h1
    have e2 : n8 s.mem (CEL + 8 * 16) = kept s.mem j 22 := h2
    have z : ∀ (x y : UInt64), ¬ (x < y - y) := fun x y q => by rw [UInt64.sub_self] at q; have := UInt64.lt_iff_toNat_lt.1 q; exact absurd this (Nat.not_lt_zero _)
    exact ⟨fun q => by have q := q.2; dsimp only at q; rw [e1] at q; exact z _ _ q, fun q => by have q := (q.resolve_left n6).2; dsimp only at q; rw [e2] at q; exact z _ _ q⟩
theorem noted_mark {x : List UInt8} (k : (rg x 22).toNat = c) (h : (g x 15 = 0) ∨ (Begun c s.mem)) : After (noted x) s (fun t => Begun c t.mem) := by
  have a : (Sys.cEL x + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
  have b : (Sys.cEL x + 8 * 16).toNat % 4294967296 = CEL + 128 := by simp only [Sys.cEL]; decide
  unfold noted; split
  · refine Sys.pk_st (Q := fun m => n8 m (CEL + 128) = c) (Sys.pk_st (a := Sys.cEL x + 8 * 16) (v := rg x 22) (Q := fun _ => True) (R := fun m => n8 m (CEL + 128) = c) (Sys.after_nil trivial) fun m m' _ _ q => ?_) fun m m' q w z => ?_
    · rw [b] at q; exact q.trans k
    · rw [a] at w z; exact ⟨z.trans k, (Sys.n8_congr fun i hi => w _ (by omega)).trans q⟩
  · rename_i n; exact Sys.after_nil (h.resolve_left fun q => n (beq_iff_eq.2 q))
/-- **a request to read, and the notes behind it** -/
theorem read_marks (a : Asks b s j) (f : phase s = 8) (k0 : kept s.mem j 0 = 1) (h : (Unmarked s.mem) ∨ (Begun (kept s.mem j 22) s.mem)) : GoesOn s j fun _ v => Begun (kept s.mem j 22) v.mem := by
  have S := seen a
  have j3 := S.j3
  obtain ⟨_, _, _, cg⟩ := who_at a.start a.rounds a.who
  have k22 := rg_at a.start a.rounds a.who (.inl f) 22 (by decide)
  have mm := (left_at a.start a.rounds f a.who a.ring).asks a.why (early (by omega) h).1 (early (by omega) h).2
  have keep : After (noted s.next) s (fun t => Begun (kept s.mem j 22) t.mem) := noted_mark k22 (h.imp (fun q => by
    have e : n8 s.mem (CEL + 8 * 15) = 0 := q
    exact (cg 15 (by decide)).trans (by show UInt64.ofNat (n8 s.mem (CEL + 8 * 15)) = 0; rw [e]; rfl)) id)
  have q := noted_q s.next
  have n512 : (512 : UInt64).toNat = 512 := rfl
  obtain ⟨s1, s2⟩ := spot_at s.next (i := g s.next 14) (a := rg s.next 6) (n := 512) (w := 1) S.who j3
  have rg0 : rg s.next 0 = 1 := UInt64.toNat_inj.1 (S.r0.trans k0)
  have E : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  have R : PRC j = 0x1330000 + 2048 * j := rfl
  have crax := rax_at (x := s.next) j3 S.who
  by_cases y : (spot s.next (g s.next 14) (rg s.next 6) 512 1 != 0 && Sys.may 9 s.next 720 (Sys.l8 s.next 704) (rg s.next 7) == 1) = true
  · have p0 := bne_iff_ne.1 (Bool.and_eq_true_iff.1 y).1
    have its := s1.1 p0
    have p1 := s2 p0 (by decide)
    obtain ⟨p2, p3⟩ := lay_in j its (by decide)
    have M : MEM j = 0x2000000 + 0x4000000 * j := rfl
    generalize ep : spot s.next (g s.next 14) (rg s.next 6) 512 1 = p at y p1
    have mm' : Sys.m s.next = go s.next (g s.next 14) (cp s.next (Sys.cEL s.next + 24) (Sys.pRC s.next (g s.next 14) + 832) 8 (cp s.next (Sys.bLK s.next) p 512 (fetch s.next (rg s.next 7) (noted s.next)))) := by
      rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_pos (by decide), ep, if_pos y]; rfl
    rw [n512] at p3
    have cp1 : p.toNat % 4294967296 = p.toNat := Nat.mod_eq_of_lt (by omega)
    refine go_goes j3 S.who mm' (rcd_q (rcd_q (rcd_q q))) ?_
    refine Sys.cp_st (Q := Begun (kept s.mem j 22)) (Sys.cp_st (Q := Begun (kept s.mem j 22)) (Sys.after_rcd keep fun t u q ob => ?_) fun m m' q w _ => ?_) fun m m' q w _ => ?_
    · simp [Sys.Obey] at ob; obtain ⟨_, _, o3, _⟩ := ob
      exact ⟨(Sys.n8_congr fun i hi => o3 _ (by omega) (by omega)).trans q.1, (Sys.n8_congr fun i hi => o3 _ (by omega) (by omega)).trans q.2⟩
    · rw [cp1] at w; exact q.keep w (.inl (by omega))
    · rw [crax] at w; exact q.keep w (.inl (by omega))
  · have mm' : Sys.m s.next = answer s.next (no (spot s.next (g s.next 14) (rg s.next 6) 512 1) 13) (noted s.next) := by
      rw [mm]; unfold asks; dsimp only; rw [rg0, if_neg (by decide), if_pos (by decide), if_neg y]
    unfold Sys.answer at mm'
    refine go_goes j3 S.who mm' (rcd_q q) (Sys.pk_st (Q := Begun (kept s.mem j 22)) keep fun m m' q w _ => ?_)
    have e : (Sys.pRC s.next (g s.next 14) + 832 + 8 * 0).toNat % 4294967296 = PRC j + 832 := by rw [UInt64.mul_zero, UInt64.add_zero]; exact crax
    rw [e] at w; exact q.keep w (.inl (by omega))
end
end Deal
