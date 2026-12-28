/- Nano/Lexer/TypNew: what a new type brings with it: the row of its `Option` (`t388`), the identities `@:T` (`t385` to `t387`), both together
(`t389`, Typ.lean), against `mkO`, `blk`, `tdef`, `addT`, `defT` (TypSpec.lean). -/
import Nano.Lexer.TypCtr
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### the identities -/
theorem t386_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {h : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432) {c : Nat} {cp : UInt64} (hc : TyR P c cp) (h4 : 5 ≤ c) :
    ∀ (n F : Nat) (i : UInt64), t.length - i.toNat < n → t.length - i.toNat < F → t386 n t u h cp i = if blk ss c F (t.drop i.toNat) then 1 else 0
  | 0, _, _, h, _ => by omega
  | _ + 1, 0, _, _, h => by omega
  | n + 1, F + 1, i, h1, h2 => by
    have L := ht.1
    have lt : i < bsize t ↔ i.toNat < t.length := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]
    simp only [t386, lt, beq_iff_eq, blk]
    by_cases hl : i.toNat < t.length
    rotate_left
    · rw [List.drop_eq_nil_of_le (by omega)]; simp [hl, splitTok]
    simp only [hl, ite_true]
    by_cases h0 : t0 t i = 0
    · simp [h0, t0_none t i L hl h0]
    obtain ⟨a1, a2, a3⟩ := t0_sound t i L hl h0
    have IH := t386_ok ht hu Wd Sc hh hc h4 n F (t0 t i) (by omega) (by omega)
    simp only [h0, ite_false, a3, IH]
    by_cases h8 : bget t i = 8
    rotate_left
    · have : ¬ slice t i.toNat (t0 t i).toNat = [8] := fun e => by
        have := splitTok_head a3; rw [e, drop_cons' hl, ← BufL.bget_eq_getD] at this; simp at this; exact h8 this.symm
      simp [h8, this, show k0 = 0 from rfl]
    obtain ⟨-, i1, D⟩ := word_at h8 (by decide) L
    have e1 : t0 t i = i + 1 := by simp [t0, h8]
    have sl : slice t i.toNat (t0 t i).toNat = [8] := by rw [e1]; exact slice_one h8 (by decide) L
    simp only [sl, h8, ite_true, beq_self_eq_true, Bool.true_and]
    have T := t232_ok ht hu Wd (i := t0 t i) Sc hh a2
    generalize t232 t u h (t0 t i) = rd at T ⊢
    obtain ⟨r, d⟩ := rd
    simp only at T ⊢
    -- the test of the code is that of the rules
    have K : ((if r = 0 then (0 : UInt64) else if d = cp then (if bget t r = 9 then bget t (t324 16777216 t (r + 1)) else 0) else 0) = 2) ↔
        (blkAt ss c (t.drop (t0 t i).toNat) = true) := by
      unfold blkAt
      unfold ty at T
      by_cases hn : (t.drop (t0 t i).toNat).head? = some 14 ∨ (t.drop (t0 t i).toNat).head? = some OPW
      · rw [ite_eq_left hn] at T
        cases en : named ss (t.drop (t0 t i).toNat) with
        | none => rw [en] at T; simp only [Option.map_none, TyAt] at T; simp [T]
        | some q =>
          obtain ⟨c', r'⟩ := q
          rw [en] at T; simp only [Option.map_some, TyAt] at T
          obtain ⟨T1, T2, T3, rfl, -⟩ := T
          have r0 : ¬ r = 0 := fun e => by rw [e] at T2; simp at T2
          have E := T1.eq_iff Wd hc
          simp only [r0, ite_false, E]
          by_cases h9 : bget t r = 9
          · obtain ⟨-, r1, D9⟩ := word_at h9 (by decide) L
            have O := t324_ok (t := t) L (k := 2) (by decide) (by decide) 16777216 (r + 1) (by omega)
            rw [D9]; simp only [h9, ite_true, Bool.and_eq_true, beq_iff_eq, O]
            by_cases ec : c' = c <;> simp [ec]
          · have : ∀ r1, t.drop r.toNat ≠ 9 :: r1 := fun r1 => word_no h9
            simp only [h9, ite_false, ite_self]
            refine iff_of_false (by decide) ?_
            split
            · rename_i r1 e; simp only [Option.some.injEq, Prod.mk.injEq] at e; exact absurd e.2 (this r1)
            · simp
      · rw [ite_eq_right hn] at T
        rw [head_drop (by decide), head_drop (by decide)] at hn
        have : named ss (t.drop (t0 t i).toNat) = none := by
          have := name_no (t := t) (i := t0 t i) (fun h => hn (.inl h))
          unfold named; split
          · rename_i e; exact absurd e (word_no fun h => hn (.inr h))
          · rename_i e; exact absurd e (word_no fun h => hn (.inr h))
          · rw [this]; rfl
        rw [this]
        simp only at T
        split at T
        · have : r = 0 := T
          simp [this]
        · have : ¬ d = cp := fun e => by have := (T.1.eq_iff Wd hc).1 e; omega
          simp [this]
    by_cases k : blkAt ss c (t.drop (t0 t i).toNat) = true
    · rw [ite_eq_left (K.2 k), k]; rfl
    · rw [ite_eq_right (mt K.1 k)]; simp only [Bool.not_eq_true] at k; rw [k, Bool.false_or]
theorem blk_nil {c F : Nat} : blk ss c F [] = false := by cases F <;> rfl
theorem tdef_nil {c : Nat} : tdef ss c [] = [] := by unfold tdef; rw [blk_nil]; rfl
theorem t387_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {cp : UInt64} (hc : TyR P c cp) (h4 : 5 ≤ c) (Sc : Scope t ss P ds u cp []) (hh : cp.toNat < 33554432) (i : UInt64) (o : W) :
    t387 t u cp i o = o ++ tdef ss c (t.drop i.toNat) := by
  have L := ht.1
  have B := t386_ok ht hu Wd Sc hh hc h4 16777216 ((t.drop i.toNat).length + 1) i (by omega) (by simp)
  simp only [t387, B, beq_iff_eq]
  unfold tdef
  generalize blk ss c ((t.drop i.toNat).length + 1) (t.drop i.toNat) = b
  cases b with
  | false => simp
  | true =>
  obtain ⟨_, _, _, _, _, a0, a1, a2, a3, S1, -, -, S2, -, -, S3, S4, S5, S6⟩ := hc.trow Wd
  have w6 := S1.rd (by omega) 6 (by simp); have w7 := S1.rd (by omega) 7 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w6 w7
  have C : ∀ o, t6 16777216 u a0 a1 o = o ++ tyW ss c := fun o => t6_any _ _ _ _ _ S2 S3 (by omega) hu
  have k1 : ∀ o : W, t260 6 281487996099590 o = o ++ [6, 14, 1, 97, 0, 8] := fun o => by simp [t260, bpush]; decide
  have k2 : ∀ o : W, t260 5 13019388937 o = o ++ [9, 14, 1, 97, 0] := fun o => by simp [t260, bpush]; decide
  have k3 : ∀ o : W, t260 2 4103 o = o ++ [7, 8] := fun o => by simp [t260, bpush]; decide
  simp only [ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false, w6, w7, C, k1, k2, k3, t385_ok ht hu Wd hc h4]
  simp [bpush]
theorem t386_end {h c i : UInt64} (L : t.length < 16777216) (hi : t.length ≤ i.toNat) (n : Nat) : t386 n t u h c i = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have : ¬ i < bsize t := by rw [UInt64.lt_iff_toNat_lt, size_nat (by omega)]; omega
    simp [t386, this]
theorem t387_end {c i : UInt64} (L : t.length < 16777216) (hi : t.length ≤ i.toNat) (o : W) : t387 t u c i o = o := by simp [t387, t386_end L hi]

/-! ### the row of `Option T` -/
/-- the text starts with `DotSpec.OPT` -/
def OptTxt (t : Buf) : Prop := Nm t 3 DotSpec.ON ∧ Nm t 10 DotSpec.NONEW ∧ Nm t 20 DotSpec.SOMEW ∧ Nm t 35 (DotSpec.fldN DotSpec.SOMEW 1)
theorem t388_ok (ht : Txt t) (hO : OptTxt t) (Wd : World t ss P u) {h cp : UInt64} {cn : Nat} (hc : TyR P cn cp) (Sc : Scope t ss P ds u h []) (hd : ds.find? (fun d => d.name == DotSpec.ON) = none) (h47 : 60 ≤ u.length) (hu : u.length ≤ 16777216)
    (hop : (P = [] ∧ h = 0) ∨ ∃ j, P.length = j + 1 ∧ P[j]? = some h) (fl : ss = [] → bget u 0 = 1) :
    (t388 t h cp u).length < 2 ^ 62 ∧ u.length + 17 ≤ (t388 t h cp u).length ∧ ((t388 t h cp u).length ≤ 16777216 →
      World t (ss ++ [mkO ss cn]) (P ++ [bsize (t388 t h cp u) - 13]) (t388 t h cp u) ∧ Scope t (ss ++ [mkO ss cn]) (P ++ [bsize (t388 t h cp u) - 13]) ds (t388 t h cp u) (bsize (t388 t h cp u) - 13) []) := by
  have L := ht.1
  obtain ⟨n1, n2, n3, n4⟩ := hO
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  have e1 : t205 u 3 10 35 cp = u ++ [3, 10, 35, cp] := t205_eq _ _ _ _ _
  have e2 : (t205 (t26 (t26 bnew 0) 0) 10 (bsize u + 2) 20 (bsize u + 4) : Buf) = [0, 0, 10, bsize u + 2, 20, bsize u + 4] := by simp [t205_eq, bpush, bnew]
  have a2 : (bsize u + 2).toNat = u.length + 2 := by rw [toU (by simp; omega), su]; rfl
  have a4 : (bsize u + 4).toNat = u.length + 4 := by rw [toU (by simp; omega), su]; rfl
  have sz : bsize (u ++ [3, 10, 35, cp]) = bsize u + 4 := by apply UInt64.toNat_inj.1; rw [a4, size_nat (by simp; omega)]; simp
  have A : At (u ++ [3, 10, 35, cp]) u.length ([3, 10] ++ [35, cp]) := at_end _ _
  have R : Rows (FldR t ss P) (u ++ [3, 10, 35, cp]) (bsize u) (bsize (u ++ [3, 10, 35, cp])) ([(DotSpec.ON, 1), (DotSpec.fldN DotSpec.SOMEW 1, cn)].map (mkF ss)) := by
    rw [sz, show bsize u + 4 = bsize u + 2 + 2 by rw [UInt64.add_assoc]; rfl]
    refine .cons (x := 3) (p := 10) (by rw [su]; exact A.left) ⟨by decide, n1, .inl (.inl ⟨rfl, rfl⟩), rfl⟩ (.cons (x := 35) (p := cp) (by rw [a2]; exact A.right) ⟨by decide, n4, hc, rfl⟩ .nil)
  have l35 : 35 < t.length := by obtain ⟨_, _, _, h, _⟩ := n4; exact (name_cases L h).1
  have C : Rows (CtrR t) [0, 0, 10, bsize u + 2, 20, bsize u + 4] 2 (bsize [0, 0, 10, bsize u + 2, 20, bsize u + 4]) (cends ((bsize u).toNat + 2) [DotSpec.NONEW, DotSpec.SOMEW] [0, 1]) := by
    show Rows _ _ 2 6 _
    refine .cons (x := 10) (p := bsize u + 2) ⟨[0, 0], [20, bsize u + 4], rfl, rfl⟩ ⟨by decide, n2, by rw [a2, su]; rfl⟩ (.cons (x := 20) (p := bsize u + 4) ⟨[0, 0, 10, bsize u + 2], [], rfl, rfl⟩ ⟨by decide, n3, by rw [a4, su]; rfl⟩ .nil)
  have T := t252_ok (ds := ds) (op := true) (cs := [DotSpec.NONEW, DotSpec.SOMEW]) (ar := [0, 1]) (h := h) (x := 3) (k := 2) (n := DotSpec.ON) ht (Wd.app [3, 10, 35, cp]) (Sc.app _) (by decide) n1 hd (by simp; omega) (by omega) R (by simp; omega) (by simp)
    (by have : cost ([(DotSpec.ON, 1), (DotSpec.fldN DotSpec.SOMEW 1, cn)].map (mkF ss)) = 24 := rfl
        omega) rfl (z := [0, 0, 10, bsize u + 2, 20, bsize u + 4]) (by simp) (by rw [ite_eq_right (by simp)]; exact ⟨by simp, C⟩) (by simp) (fun _ => rfl) (fun _ => by simp) (fun _ => hop)
    (fun h => by
      have := fl h
      rw [BufL.bget_eq_getD] at this ⊢; simp only [UInt64.toNat_zero, List.getD_eq_getElem?_getD] at this ⊢; rw [List.getElem?_append_left (by omega)]; exact this)
  rw [sz] at T
  have E : t388 t h cp u = t252 t h 3 (bsize u) (bsize u + 4) 2 [0, 0, 10, bsize u + 2, 20, bsize u + 4] (u ++ [3, 10, 35, cp]) := by simp only [t388, e1, e2]
  rw [E]
  obtain ⟨T1, T2, -, T3⟩ := T
  exact ⟨T1, by simp only [List.length_append, List.length_cons, List.length_nil] at T2; omega, T3⟩

/-! ### a new type with its `Option` and their identities -/
theorem isO_app {s : S} (h0 : ss ≠ []) : isO (ss ++ [s]) 5 = isO ss 5 := by
  unfold isO; rw [row_old (by have := List.length_pos_iff.2 h0; omega)]
theorem isO_addT {s : S} (h : isO ss 5 = true) : isO (addT ss s) 5 = true := by
  have h0 : ss ≠ [] := by rintro rfl; cases h
  simp only [addT, h, ite_true]; rw [isO_app (by simp), isO_app h0, h]
/-- the name of the row of an `Option` belongs to a type, so to no def -/
theorem on_free (S : Scope t ss P ds u h []) (hc : codeOf ss DotSpec.ON ≠ none) : ds.find? (fun d => d.name == DotSpec.ON) = none := by
  obtain ⟨l, g, -, -, G, -⟩ := S
  cases e : g.lookup DotSpec.ON with
  | none => exact absurd ((G _).2 e).1 hc
  | some q => rcases (G _).1 q e with ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩
              · exact absurd h hc
              · exact h
/-- the texts of the names of `Option` are there if the program has it -/
def OptOk (t : Buf) (ss : List S) : Prop := isO ss 5 = true → OptTxt t ∧ codeOf ss DotSpec.ON ≠ none
theorem OptOk.new {s : S} (H : OptOk t ss) (ho : ss = [] → s.opt = false) : OptOk t (addT ss s) := by
  intro h
  by_cases h0 : isO ss 5 = true
  · obtain ⟨a, b⟩ := H h0
    refine ⟨a, ?_⟩
    simp only [addT, h0, ite_true]; rw [codeOf_app, codeOf_app]; split <;> (try split) <;> simp [b]
  · exfalso
    simp only [addT, h0] at h
    by_cases n : ss = []
    · subst n; have := ho rfl; simp [isO, row, this] at h
    · rw [if_neg (by simp), isO_app n] at h; exact h0 h
theorem addT_ne {s : S} : addT ss s ≠ [] := by unfold addT; dsimp only; split <;> simp
theorem defT_nil {s : S} : defT ss s [] = [] := by simp [defT, tdef_nil]
theorem t389_ok (ht : Txt t) {s : S} {p i : UInt64} (hO : OptOk t ss) (h1 : ss = [] → s.opt = false) (hp : p = bsize u - 13) (h47 : 60 ≤ u.length) (h62 : u.length < 2 ^ 62)
    (inv : u.length ≤ 16777216 → World t (ss ++ [s]) (P ++ [p]) u ∧ Scope t (ss ++ [s]) (P ++ [p]) ds u p []) (o : W) :
    u.length ≤ (t389 t p i u o).1.length ∧ (t389 t p i u o).1.length < 2 ^ 62 ∧ (t.length ≤ i.toNat → (t389 t p i u o).2 = o) ∧ ((t389 t p i u o).1.length ≤ 16777216 → (t389 t p i u o).2 = o ++ defT ss s (t.drop i.toNat) ∧
      ∃ P', World t (addT ss s) P' (t389 t p i u o).1 ∧ Scope t (addT ss s) P' ds (t389 t p i u o).1 (bsize (t389 t p i u o).1 - 13) [] ∧ (bsize (t389 t p i u o).1 - 13).toNat < 33554432) := by
  have L := ht.1
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  have En : ∀ u' : Buf, t.length ≤ i.toNat → ∀ o', t387 t u' p i o' = o' := fun u' h o' => t387_end L h o'
  by_cases big : 16777216 < bsize u
  · have : ¬ u.length ≤ 16777216 := by rw [UInt64.lt_iff_toNat_lt, su] at big; simp at big; omega
    simp only [t389, big, ite_true, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, ite_false]
    refine ⟨Nat.le_refl _, h62, fun h => ?_, fun h => absurd h this⟩
    split
    · rfl
    · exact En u h o
  have small : u.length ≤ 16777216 := by rw [UInt64.lt_iff_toNat_lt, su] at big; simp at big; omega
  obtain ⟨Wd, Sc⟩ := inv small
  have lP : P.length = ss.length := by have := Wd.len; simpa using this
  have pn : p.toNat < 33554432 := by rw [hp, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, su]; simp; omega), su]; omega
  have Tp : TyR (P ++ [p]) (ss.length + 5) p := .inr ⟨by omega, by simp [← lP]⟩
  have FG : bget u 0 = 1 ↔ isO ss 5 = true := by
    rw [Wd.flag (by simp)]
    by_cases h0 : ss = []
    · subst h0; have := h1 rfl; simp [isO, row, this]
    · rw [isO_app h0]; cases isO ss 5 <;> simp
  -- the identity on the type itself
  have I1 : (if 2 < t311 u p then o else t387 t u p i o) = o ++ (if isE (ss ++ [s]) (ss.length + 5) then [] else tdef (ss ++ [s]) (ss.length + 5) (t.drop i.toNat)) := by
    rw [t311_ok (by omega) Wd (.inr Tp)]; simp only [kd_e]
    split
    · simp
    · exact t387_ok ht (by omega) Wd Tp (by omega) Sc pn i o
  simp only [t389, big, ite_false, beq_iff_eq, FG, I1]
  cases hs : isO ss 5 with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨Nat.le_refl _, h62, fun h => ?_, fun _ => ⟨by simp [defT, hs], P ++ [p], ?_⟩⟩
    · rw [List.drop_eq_nil_of_le h, tdef_nil]; simp
    · rw [← hp]; simp only [addT, hs, Bool.false_eq_true, ite_false]; exact ⟨Wd, Sc, pn⟩
  | true =>
    simp only [ite_true]
    obtain ⟨O1, O2⟩ := hO hs
    have hc : codeOf (ss ++ [s]) DotSpec.ON ≠ none := by rw [codeOf_app]; split <;> simp [O2]
    obtain ⟨T1, T2, T3⟩ := t388_ok (ds := ds) ht O1 Wd Tp Sc (on_free Sc hc) h47 small (.inr ⟨P.length, by simp, by simp⟩) (fun h => by simp at h)
    generalize t388 t p p u = u1 at *
    refine ⟨by omega, T1, fun h => ?_, fun sm => ?_⟩
    · rw [t387_end L h, List.drop_eq_nil_of_le h, tdef_nil]; simp
    · obtain ⟨W1, S1⟩ := T3 sm
      have s1 : (bsize u1).toNat = u1.length := size_nat (by omega)
      have q1 : (bsize u1 - 13).toNat < 33554432 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, s1]; simp; omega), s1]; omega
      have Tq : TyR (P ++ [p] ++ [bsize u1 - 13]) (ss.length + 6) (bsize u1 - 13) := .inr ⟨by omega, by
        have e : ss.length + 6 - 5 = (P ++ [p]).length := by rw [List.length_append, List.length_singleton]; omega
        rw [e]; simp⟩
      have aT : addT ss s = ss ++ [s] ++ [mkO (ss ++ [s]) (ss.length + 5)] := by simp only [addT, hs, ite_true]
      refine ⟨?_, _, by rw [aT]; exact W1, by rw [aT]; exact S1, q1⟩
      rw [t387_ok ht (by omega) W1 Tq (by omega) S1 q1, List.append_assoc]
      simp only [defT, hs, ite_true, aT]
end TypSound
