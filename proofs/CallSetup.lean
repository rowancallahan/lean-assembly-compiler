-- SPDX-License-Identifier: GPL-2.0-only
import CallLoop
/-! # nano/next/call.lean: a tool whose options are right: where its options and its files stand -/
namespace Call
open Script (codeW)
/-- the options that a tool gets, as `Operands.gave` has them -/
def optsOf (n : Text) (args ops : List Text) : List Text := if flagsOf n = [] ∧ valuesOf n = [] then [] else args.take (args.length - ops.length)
/-- what `call` knows of it, each time -/
structure Set' (J : Job) (l : List (UInt8 × Text)) (ops fr names bk : List Text) : Prop where
  args : J.args = fr ++ (names ++ bk)
  is : names = namesOf (letter J.n) l ops
  back : names ≠ [] → bk = if letter J.n = 102 then ops.drop (ops.length - 1) else []
  know : ∀ (x : List UInt8) (e a : UInt64), Seg x wORDS e J.T → a.toNat = J.pre.length → let g := about x (wORDS + a) e
    kIND g = letter J.n ∧ bAD g = (kindOf J.n).2.1.toUInt64 ∧ pLACE g = (placeOf J.n).toUInt64 ∧ pROG g = UInt64.ofNat (progOf J.n) ∧ oPS g ≠ 0 ∧ lET g = bits l 0 ∧ mANY g = UInt64.ofNat names.length ∧
    Seg x (fROM g) (tO g) (codeW J.args) ∧ Seg x (fROM g) (oWN g) (codeW (optsOf J.n J.args ops)) ∧ Seg x (oPS g) (tO g) (codeW ops) ∧ Seg x (fST g) (lST g) (codeW names) ∧
    (names ≠ [] → (fST g).toNat = 64 + posOf J fr ∧ (lST g).toNat = 64 + posOf J (fr ++ names) ∧ Seg x (fROM g) (fST g) (codeW fr) ∧ Seg x (lST g) (tO g) (codeW bk))
theorem setup {J : Job} (k : J.Ok) (hT : J.T.length ≤ 60000) {l : List (UInt8 × Text)} {ops : List Text} (ho : options (flagsOf J.n) (valuesOf J.n) [] J.args = some (l, ops)) : ∃ fr bk, Set' J l ops fr (namesOf (letter J.n) l ops) bk := by
  obtain ⟨p, hp⟩ := options_suffix _ _ _ _ _ _ ho
  have key : ∃ fr bk, J.args = fr ++ (namesOf (letter J.n) l ops ++ bk) ∧ (namesOf (letter J.n) l ops ≠ [] → bk = if letter J.n = 102 then ops.drop (ops.length - 1) else []) ∧ (namesOf (letter J.n) l ops = [] → letter J.n ≠ 102 → bk = []) ∧ (letter J.n = 102 → fr = p) := by
    unfold namesOf
    by_cases h1 : letter J.n = 103 ∨ letter J.n = 104
    · have h2 : letter J.n ≠ 102 := by rcases h1 with h | h <;> rw [h] <;> decide
      rw [if_pos h1]; split
      · exact ⟨p, [], by simp [hp], fun _ => by first | rfl | rw [if_neg h2], fun _ _ => rfl, fun h => absurd h h2⟩
      · exact ⟨p ++ ops.take 1, [], by rw [List.append_nil, List.append_assoc, List.take_append_drop, hp], fun _ => by first | rfl | rw [if_neg h2], fun _ _ => rfl, fun h => absurd h h2⟩
    · rw [if_neg h1]; split
      · exact ⟨p, ops.drop (ops.length - 1), by rw [List.take_append_drop, hp], fun _ => rfl, fun _ h => absurd (by assumption) h, fun _ => rfl⟩
      · exact ⟨p, [], by simp [hp], fun _ => rfl, fun _ _ => rfl, fun h => absurd h (by assumption)⟩
  obtain ⟨fr, bk, ka, kb, kc, kd⟩ := key
  refine ⟨fr, bk, ka, rfl, kb, fun x e a hx ha => ?_⟩
  have A := k.knows hx ha; have O := A.opts; rw [ho] at O
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := O
  generalize namesOf (letter J.n) l ops = names at *
  have w : wORDS.toNat = 64 := rfl
  have r1 := A.rest.le; have r2 := hx.le; have r3 := A.words.le; have r5 := o5.le; have r4 := o2.le
  have tl : J.T.length = posOf J J.args + J.r.length := by rw [k.tape]; simp [codeW_len, posOf]; omega
  have p1 : posOf J J.args = posOf J fr + Shell.size names + Shell.size bk := by rw [ka, ← List.append_assoc, pos_app, pos_app]
  rw [codeW_len] at r3 r4 r5
  have p0 : posOf J J.args = posOf J [] + Shell.size J.args := by rw [← pos_app]; rfl
  have ops1 : posOf J J.args = posOf J p + Shell.size ops := by rw [← pos_app, hp]
  have tn : (tO (about x (wORDS + a) e)).toNat = 64 + posOf J J.args := by omega
  have fn : (fROM (about x (wORDS + a) e)).toNat = 64 + posOf J [] := by omega
  -- a piece of the words between two places
  have piece : ∀ {u v : UInt64} (b c d : List Text), J.args = b ++ (c ++ d) → u.toNat = 64 + posOf J b → v.toNat = 64 + posOf J (b ++ c) → Seg x u v (codeW c) := fun {u v} b c d h hu hv => by
    have s := tape_at k h hx hu; rw [codeW_app, List.append_assoc] at s
    obtain ⟨m, m1, m2⟩ := s.append
    have := m1.le; rw [codeW_len] at this; rw [pos_app] at hv
    rw [show v = m from UInt64.toNat_inj.1 (by omega)]; exact m1
  have own : Seg x (fROM (about x (wORDS + a) e)) (oWN (about x (wORDS + a) e)) (codeW (optsOf J.n J.args ops)) := by
    unfold optsOf; rw [o4]
    by_cases c : flagsOf J.n = [] ∧ valuesOf J.n = []
    · rw [if_pos c, if_pos c]; exact Seg.none hx.1 (by omega)
    · rw [if_neg c, if_neg c]
      have : J.args.take (J.args.length - ops.length) = p := by rw [← hp]; simp
      rw [this]; exact piece [] p ops (by simp [hp]) fn (by show _ = 64 + posOf J p; omega)
  refine ⟨A.kind, A.bad, A.place, A.prog, o1, o3, o6, A.words, own, o2, o5, fun hn => ?_⟩
  have r7 := (o7 hn).le; rw [codeW_len, ← kb hn] at r7
  have ln : (lST (about x (wORDS + a) e)).toNat = 64 + posOf J (fr ++ names) := by rw [pos_app]; omega
  have sn : (fST (about x (wORDS + a) e)).toNat = 64 + posOf J fr := by omega
  exact ⟨sn, ln, piece [] fr (names ++ bk) ka fn (by show _ = 64 + posOf J fr; exact sn), piece (fr ++ names) bk [] (by rw [ka]; simp) ln (by rw [tn, ka]; simp)⟩
end Call
