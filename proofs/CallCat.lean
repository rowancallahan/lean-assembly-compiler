-- SPDX-License-Identifier: GPL-2.0-only
import CallOne
/-! # nano/next/call.lean: `cat`, which `call` does itself; no program runs -/
namespace Call
open Base (Mem slice write)
open Script (le4 eventB codeW)
open Shell (Gave)
open Operands (How Takes takes)
open Brain (cp bODY rAW iNP cOL rES mSG rOW sCA pTH l4)
def catT : Tool := fun args _ inp => if (options [] [] [] args).isNone then (1, []) else Tool.cat.spec args [inp] []
theorem cat_is (i : Text) : catT [] [] i = (0, i) := by simp [catT, options, Tool.cat.spec]
theorem cat_filed : Filed (txt "cat") catT { how := .behind } := ⟨by rfl, rfl, by decide +kernel⟩
theorem cat_letter : letter (txt "cat") = 99 := by decide +kernel
theorem kind_cat : (kindOf (txt "cat")).2.1 = 1 ∧ flagsOf (txt "cat") = [] ∧ valuesOf (txt "cat") = [] := ⟨rfl, rfl, rfl⟩
theorem reads_cat {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 99) : reads x e v g s = if mANY g = 0 then (if v = 0 then no x e 4 s else ready x e { s with ne := v - 1, st := 0, o := cp iNP rES (v - 1) s.o }) else file x e (fST g) (place 99 0 0) 0 3 s := by
  unfold reads input; dsimp only; rw [h]
  by_cases q : mANY g = 0
  · by_cases r : v = 0
    · rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos (by rw [q]; rfl), if_neg (by decide), if_pos (by rw [r]; rfl), if_pos q, if_pos r]
    · rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_pos (by rw [q]; rfl), if_neg (by decide), if_neg (by simpa using r), if_pos (by decide), if_pos q, if_neg r]
  · rw [if_neg (by simp), if_neg (by simp), if_neg (by simp), if_neg (by simpa using q), if_pos (by decide), if_neg q]
theorem collected_cat {x : List UInt8} {e v : UInt64} {g : Buf} {s : C} (h : kIND g = 99) : collected x e v g s = if 900000 < s.co then big x e s else if s.th = 0 then none' x e (if s.mi = 0 then 0 else bAD g) s else ready x e { s with ne := s.co, st := if s.mi = 0 then 0 else bAD g, o := cp cOL rES s.co s.o } := by
  unfold collected; dsimp only; rw [h, if_neg (by decide), if_neg (by simp), if_neg (by simp)]
  rw [show (s.co + if ((99 : UInt64) == 112) = true then v - 1 else 0) = s.co by rw [if_neg (by decide), UInt64.add_zero]]
  simp only [show ((99 : UInt64) == 112) = false from rfl, show ((99 : UInt64) == 102) = false from rfl, show ((99 : UInt64) == 118) = false from rfl, show ((99 : UInt64) == 117) = false from rfl, show ((99 : UInt64) == 99) = true from rfl, Bool.or_false, Bool.false_eq_true, if_false, if_true, beq_iff_eq]
/-- **`cat` does what the specification says** -/
theorem cat_tool {D : Disk} {P : Nat → Text → Option Text} (hP : Right P prog) (short : ∀ p, 254 < p.length → D p = none) : ToolOk D P (txt "cat") := by
  intro R J x e M s k q G hx S hm Kw Ke
  have W : Wants D P R J (Prompt.tool D helpText (J.n :: J.args) J.inp) s.lf.toNat := ⟨Kw, Ke⟩
  have hT := S.same.fits.words
  have F : Filed J.n catT { how := .behind } := by rw [q]; exact cat_filed
  have c99 : letter J.n = 99 := by rw [q]; exact cat_letter
  obtain ⟨bad, t3, t4⟩ : (kindOf J.n).2.1 = 1 ∧ flagsOf J.n = [] ∧ valuesOf J.n = [] := by rw [q]; exact kind_cat
  cases ho : options [] [] [] J.args with
  | none =>
    refine wrong_ok hP k F hx S ho (fun h => absurd q h) (fun _ => by unfold catT; rw [ho]; rfl) (by rw [q]; unfold Place3; decide +kernel) hm (by
      have z : (Prompt.tool D helpText (J.n :: J.args) J.inp).work = 0 := by rw [filed_eq F, lim_work]; unfold Operands.gave; rw [ho]; dsimp only; unfold Operands.gets; split <;> rfl
      exact W.free z)
  | some r =>
    obtain ⟨l, ops⟩ := r
    rw [filed_eq F, one_eq (c := 98) (by rfl) (.inl rfl) (fun h => by cases h) _ ho] at W
    obtain ⟨fr, bk, S'⟩ := setup k hT (l := l) (ops := ops) (by rw [t3, t4]; exact ho)
    have nn : namesOf (letter J.n) l ops = ops := by unfold namesOf; rw [c99, if_neg (by decide), if_neg (by decide)]
    rw [nn] at S'
    have o0 : optsOf J.n J.args ops = [] := if_pos ⟨t3, t4⟩
    rw [start_right k hT F S' hx S.same.at_, show ({ how := .behind } : Takes).how.gets = false from rfl, o0] at hm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := S'.know x e s.a hx S.same.at_
    unfold oneGave at W; simp only [and_self, if_true, cat_is] at W
    rw [if_neg (by decide)] at W
    simp only [Bool.false_eq_true, if_false] at hm; rw [if_neg (by decide)] at hm
    by_cases c2 : Operands.dashed ops
    · rw [if_pos c2] at hm W
      exact no_ok hx S 3 hm (congrArg _ (no_is 3 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
    rw [if_neg c2] at hm W
    rw [reads_cat (g1.trans c99), g7] at hm
    have nl : ops.length ≤ 60000 := by
      have a := size_args k hT; have b := size_ge J.args; have c := congrArg List.length S'.args; simp only [List.length_append] at c; omega
    by_cases c3 : ops = []
    · rw [if_pos c3] at W; rw [if_pos (by rw [c3]; rfl)] at hm
      have I := S.inp; unfold Inp at I
      cases hi : J.inp with
      | none =>
        rw [hi] at I W; rw [if_pos I] at hm
        exact no_ok hx S 4 hm (congrArg _ (no_is 4 _ (by decide +kernel))) (W.free (by rw [lim_work]; rfl))
      | some i =>
        rw [hi] at I W; rw [if_neg (fun q => by rw [q] at I; exact absurd I.1 (by simp))] at hm
        have li := k.small i hi
        have E := ends_copy S.same (Made.none M s S.o S.b) (by decide) (by rw [S.b]; exact Nat.zero_le _) (ms := []) (by rw [List.append_nil]; exact S.said) (by rw [List.append_nil]; exact pot_of S.same) iNP (s.ni - 1) 0 (out := i) 0 (by decide) (by rw [sub_nat (by rw [I.1]; show 1 ≤ _; omega), I.1]; rfl) (by omega) I.2
        exact (W.free (by rw [lim_work]; rfl)) x e M _ _ _ hx hm rfl E
    rw [if_neg c3, if_neg (by simp), if_neg (fun q => absurd q.1 (by decide)), if_neg (fun q => absurd q.1 (by decide))] at W
    have m0 : UInt64.ofNat ops.length ≠ 0 := fun q => c3 (List.length_eq_zero_iff.1 (by have := congrArg UInt64.toNat q; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; exact this))
    rw [if_neg m0] at hm
    have jo : Joined (letter J.n) := .inr (.inl c99)
    have cc : ∀ l, coll (letter J.n) l = coll 98 l := fun l => by rw [c99]; unfold coll adding; simp only [show ((99 : UInt64) = 108 ∨ (99 : UInt64) = 97) = False from eq_false (by decide), show ((98 : UInt64) = 108 ∨ (98 : UInt64) = 97) = False from eq_false (by decide)]
    obtain ⟨f1, f2, f3, f4, -⟩ := S.fresh
    obtain ⟨nm, rest, hr⟩ := List.exists_cons_of_ne_nil c3
    have ht : target 3 (letter J.n) s = place 99 0 0 := by unfold target; rw [if_neg (by decide), c99, f2, f3]
    have l32 := S.same.fits.small.lf
    generalize hg : (if 900000 < (coll 98 (thereOf (Prompt.file D) ops)).length then _ else _ : Gave) = gg at W
    have wk : gg.work = workOf (Prompt.file D) 9 ops := by rw [← hg]; split <;> rfl
    unfold Wants at W; rw [lim_work, wk] at W
    refine loop_ok G short k S'.args (.inl rfl) (lies_keeps jo) (fun x e a hx ha => ?_) W.1 (came_joined k S'.args jo (fun x e a hx ha => (S'.know x e a hx ha).1) l32) (fun x e M s j N hx md hI hm => ?_) rest [] nm hr hx (S.mid k S'.args f1 _ 9) ⟨by rw [f2]; rfl, by rw [f3]; rfl, f4, fun _ => rfl⟩ ?_ (by rw [ht]; exact hm)
    · obtain ⟨a1, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e a hx ha; exact ⟨a1, (a2 c3).2.1⟩
    · obtain ⟨g1, g2, -⟩ := S'.know x e s.a hx md.same.at_
      obtain ⟨i1, i2, i3, i4⟩ := hI
      rw [cc] at i2 i4
      have ml := md.lf
      rw [finish_3, collected_cat (g1.trans c99), g2, bad] at hm
      have K := W.2 (by omega)
      have ca := count_all (Prompt.file D) ops
      have mi0 : s.mi = 0 ↔ missingOf (Prompt.file D) ops = [] := by rw [← UInt64.toNat_inj, md.mi]; exact List.length_eq_zero_iff
      have th0 : s.th = 0 ↔ thereOf (Prompt.file D) ops = [] := by rw [← UInt64.toNat_inj, i1]; exact List.length_eq_zero_iff
      have w : (if s.mi = 0 then 0 else (1 : UInt8).toUInt64) = (if missingOf (Prompt.file D) ops = [] then (0 : UInt8) else 1).toUInt64 := by
        by_cases q : s.mi = 0
        · rw [if_pos q, if_pos (mi0.1 q)]; rfl
        · rw [if_neg q, if_neg (fun z => q (mi0.2 z))]
      have pot : Pot (J.said ++ (missingOf (Prompt.file D) ops).flatten).length s.lf.toNat J.y := by
        have a := md.pot; have b := pos_le k (a := fr ++ ops) (b := bk) (by rw [S'.args, List.append_assoc]); have c := k.ends.2; have d := md.same.fits.words
        exact a.mono (by omega) (Nat.le_refl _) (by omega)
      have co : (900000 < s.co) ↔ 900000 < (coll 98 (thereOf (Prompt.file D) ops)).length := by rw [UInt64.lt_iff_toNat_lt, i2]; exact Iff.rfl
      simp only [w, co] at hm
      rw [← hg] at K
      by_cases c4 : 900000 < (coll 98 (thereOf (Prompt.file D) ops)).length
      · rw [if_pos c4] at hm K; rw [lim_big] at K
        exact K x e M _ j N hx hm (by dsimp only; omega) (ends_big md.same md.made md.few md.room md.said 900001 (by decide) (by decide) _)
      rw [if_neg c4] at hm K
      by_cases c5 : thereOf (Prompt.file D) ops = []
      · rw [if_pos (th0.2 c5)] at hm; rw [if_pos c5, lim_nil] at K
        exact K x e M _ j N hx hm (by dsimp only; omega) (ends_none md.same md.made md.few md.room md.said pot _ _)
      · rw [if_neg (fun q => c5 (th0.1 q))] at hm; rw [if_neg c5] at K
        exact K x e M _ _ _ hx hm (by dsimp only; omega) (ends_copy md.same md.made md.few md.room md.said pot cOL s.co _ _ (by decide) i2 (by omega) (i4 (by omega)))
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, a2⟩ := S'.know x e s.a hx S.same.at_; rw [List.append_nil]; exact (a2 c3).1
end Call
