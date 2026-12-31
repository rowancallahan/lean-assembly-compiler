-- SPDX-License-Identifier: GPL-2.0-only
import CallLines
/-! # nano/next/call.lean: what it knows of a tool: its line in the table, its words, its files -/
namespace Call
open Script (codeW fuel fuel')
open Operands (How Takes takes)
theorem or_and (a b m : UInt64) : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply UInt64.toBitVec_inj.1; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]; ext i hi; simp [Bool.and_or_distrib_right]
theorem or_zero (a b : UInt64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h; have h := congrArg UInt64.toBitVec h; simp only [UInt64.toBitVec_or] at h
    have g : ∀ i (hi : i < 64), (a.toBitVec[i] || b.toBitVec[i]) = false := fun i hi => by have := congrArg (fun z : BitVec 64 => z[i]) h; simpa using this
    constructor <;> (apply UInt64.toBitVec_inj.1; ext i hi; have := g i hi; simp_all)
  · rintro ⟨rfl, rfl⟩; rfl
/-- is one of the letters of the mask among the options? -/
theorem bits_and (m : UInt64) (l : List (UInt8 × Text)) : ∀ r, bits l r &&& m = 0 ↔ r &&& m = 0 ∧ ∀ o ∈ l, bitB o.1 &&& m = 0 := by
  induction l with
  | nil => intro r; simp [bits]
  | cons o l ih => intro r; rw [show bits (o :: l) r = bits l (r ||| bitB o.1) from rfl, ih, or_and, or_zero]; simp [and_assoc]
theorem valueOf_none (c : UInt8) (l : List (UInt8 × Text)) : valueOf c l = none ↔ ∀ o ∈ l, o.1 ≠ c := by
  induction l with
  | nil => simp [valueOf]
  | cons o l ih =>
    obtain ⟨b, a⟩ := o; rw [valueOf]; cases h : valueOf c l with
    | some a => rw [h] at ih; exact ⟨fun q => by simp at q, fun q => absurd (ih.2 fun o ho => q o (by simp [ho])) (by simp)⟩
    | none => rw [h] at ih; have ih := ih.1 rfl; by_cases q : b = c <;> simp [q]; exact fun a b h => ih (a, b) h
theorem bit_of (c : UInt8) (m : UInt64) (hm : ∀ b : UInt8, bitB b &&& m = 0 ↔ b ≠ c) (l : List (UInt8 × Text)) : bits l 0 &&& m = 0 ↔ valueOf c l = none := by
  rw [bits_and, valueOf_none]; simp [hm]
theorem masks : ∀ p ∈ [((101 : UInt8), (1 : UInt64)), (113, 2), (108, 4), (119, 8), (109, 16), (99, 32)], ∀ b : UInt8, bitB b &&& p.2 = 0 ↔ b ≠ p.1 := by
  have : ∀ p ∈ [((101 : UInt8), (1 : UInt64)), (113, 2), (108, 4), (119, 8), (109, 16), (99, 32)], ∀ b : Fin 256, bitB (UInt8.ofFin b) &&& p.2 = 0 ↔ UInt8.ofFin b ≠ p.1 := by decide +kernel
  exact fun p hp b => this p hp b.toFin
/-! ## Its files -/
/-- the letter as `call` compares it -/
def letter (n : Text) : UInt64 := UInt64.ofNat (kindOf n).1.toNat
/-- the words that are files, among those behind the options; `l`: the options -/
def namesOf (h : UInt64) (l : List (UInt8 × Text)) (ops : List Text) : List Text :=
  if h = 103 ∨ h = 104 then (if (valueOf 101 l).isSome then ops else ops.drop 1) else if h = 102 then ops.take (ops.length - 1) else ops
theorem past_word {x : List UInt8} {i e : UInt64} {w r : Text} (h : Seg x i e (w ++ 15 :: r)) (hw : Big w) : Seg x i (past x i) (w ++ [15]) := by
  obtain ⟨-, b, -⟩ := past_eq h hw
  obtain ⟨k, k1, k2⟩ := (h.of_eq (show w ++ 15 :: r = (w ++ [15]) ++ r by simp)).append
  rw [show past x i = k from UInt64.toNat_inj.1 (by have := b.le; have := k2.le; omega)]; exact k1
theorem but1_eq (ws : List Text) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64}, Seg x i e (codeW ws) → (∀ w ∈ ws, Big w) → ws.length ≤ n → 2 ≤ ws.length → Seg x i (but1 n x i e) (codeW (ws.take (ws.length - 1))) ∧ Seg x (but1 n x i e) e (codeW (ws.drop (ws.length - 1))) := by
  induction ws with
  | nil => intro n x i e _ _ _ h; simp at h
  | cons w ws ih =>
    intro n x i e h hw hn h2; obtain ⟨n, rfl⟩ := fuel' hn (by simp)
    rw [codeW_cons] at h
    obtain ⟨-, k2, -⟩ := past_eq h (hw w (by simp)); have k1 := past_word h (hw w (by simp))
    have hw' : ∀ u ∈ ws, Big u := fun u hu => hw u (by simp [hu])
    cases ws with
    | nil => simp at h2
    | cons u ws =>
      rw [but1, if_pos (h.pos (by simp)), if_pos (k2.pos (codeW_pos _ _))]
      cases ws with
      | nil =>
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
        have k3 := k2; rw [codeW_cons] at k3; have k4 := (past_eq k3 (hw' u (by simp))).2.1
        rw [but1, if_pos (k2.pos (codeW_pos _ _)), if_neg (Seg.nil k4)]
        exact ⟨k1.of_eq (by simp [codeW]), k2⟩
      | cons y ws =>
        obtain ⟨a, b⟩ := ih n k2 hw' (by simpa using hn) (by simp)
        have e : (w :: u :: y :: ws).length - 1 = (u :: y :: ws).length - 1 + 1 := by simp
        rw [e, List.take_succ_cons, List.drop_succ_cons]
        exact ⟨(k1.join a).of_eq (by simp [codeW]), b⟩
theorem but1_one {x : List UInt8} {i e : UInt64} {ws : List Text} (h : Seg x i e (codeW ws)) (hw : ∀ w ∈ ws, Big w) (h2 : ws.length < 2) (n : Nat) : but1 (n + 1) x i e = i := by
  match ws, h2 with
  | [], _ => rw [but1, if_neg (Seg.nil h)]; exact (Seg.nil_eq h).symm
  | [w], _ => rw [codeW_cons] at h; rw [but1, if_pos (h.pos (by simp)), if_neg (Seg.nil (past_eq h (hw w (by simp))).2.1)]
/-- **what `about` finds** for the tool `n` with the words `args` behind it -/
structure Knows (x : List UInt8) (g : Buf) (n : Text) (args : List Text) (r : Text) (e : UInt64) : Prop where
  kind : kIND g = letter n
  bad : bAD g = (kindOf n).2.1.toUInt64
  place : pLACE g = (placeOf n).toUInt64
  prog : pROG g = UInt64.ofNat (progOf n)
  words : Seg x (fROM g) (tO g) (codeW args)
  rest : Seg x (tO g) e r
  opts : match options (flagsOf n) (valuesOf n) [] args with
    | none => oPS g = 0
    | some (l, ops) => oPS g ≠ 0 ∧ Seg x (oPS g) (tO g) (codeW ops) ∧ lET g = bits l 0 ∧ oWN g = (if flagsOf n = [] ∧ valuesOf n = [] then fROM g else oPS g) ∧
      Seg x (fST g) (lST g) (codeW (namesOf (letter n) l ops)) ∧ mANY g = UInt64.ofNat (namesOf (letter n) l ops).length ∧ (namesOf (letter n) l ops ≠ [] → Seg x (lST g) (tO g) (codeW (if letter n = 102 then ops.drop (ops.length - 1) else [])))
theorem letters_of {n : Text} (h : Line n) : Letters table (lineAt n + 6) (find (len' table) table (lineAt n + 6) 47 + 1) (flagsOf n) (valuesOf n) := by
  have hr := h.room; have hl := h.letters
  have T : table.length < 2 ^ 32 := by decide +kernel
  have e6 : (lineAt n + 6).toNat = (lineAt n).toNat + 6 := by rw [UInt64.toNat_add]; show (_ + 6) % _ = _; omega
  have s : Seg table (lineAt n + 6) (len table) (flagsOf n ++ 47 :: (valuesOf n ++ 10 :: table.drop ((lineAt n).toNat + 6 + ((flagsOf n).length + (valuesOf n).length + 2)))) := by
    refine ⟨T, ?_, ?_, by rw [Parse.len_eq T]; exact Nat.le_refl _⟩
    · rw [e6, Parse.len_eq T, List.drop_length, List.append_nil, ← List.take_append_drop ((flagsOf n).length + (valuesOf n).length + 2) (table.drop ((lineAt n).toNat + 6)), hl, List.drop_drop]; simp
    · rw [e6, Parse.len_eq T]; simp; omega
  refine ⟨⟨_, _, 47, s, .inl rfl⟩, ⟨len table, table.drop ((lineAt n).toNat + 6 + ((flagsOf n).length + (valuesOf n).length + 2)), 10, ?_, .inr rfl⟩, h.fl, h.wl⟩
  have q := s.skip (UInt64.ofNat ((flagsOf n).length + 1)) (by rw [UInt64.toNat_ofNat']; simp; omega)
  rw [show lineAt n + 6 + UInt64.ofNat ((flagsOf n).length + 1) = find (len' table) table (lineAt n + 6) 47 + 1 by
    rw [h.slash]; apply UInt64.toNat_inj.1; rw [UInt64.toNat_add, e6, UInt64.toNat_add, UInt64.toNat_add (lineAt n), UInt64.toNat_ofNat', UInt64.toNat_ofNat']; show _ = ((_ + 7) % _ + _) % _; omega] at q
  refine q.of_eq ?_
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ← List.drop_drop, List.drop_left]; rfl
theorem about_eq {n : Text} (hn : n ∈ Prompt.toolNames []) {args : List Text} (ha : ∀ w ∈ args, Big w) {x : List UInt8} {a e : UInt64} {r : Text} (h : Seg x a e (21 :: (codeW (n :: args) ++ r))) (hr : Stops r) : Knows x (about x a e) n args r e := by
  have L := lines_are n hn; have bn : Big n := fun b hb => .inl (L.big b hb)
  obtain ⟨-, -, h0, -⟩ := Seg.cons h; rw [codeW_cons, List.append_assoc, List.cons_append] at h0
  have hj : line (len' table) x (a + 1) table 0 = lineAt n := line_eq bn h0 (Seg.all (n ++ [15]) (by have := h0.le; simp at this ⊢; omega)) _ _
  obtain ⟨-, h1, -⟩ := past_any (w := 21 :: n) (r := codeW args ++ r) (h.of_eq (by rw [codeW_cons]; simp)) (by simpa using bn.not15)
  obtain ⟨h2, h3⟩ := last_eq h1 ha hr
  have O := (opts_eq (letters_of L) [] args).2 rfl (len' x) (r := 0) ha h2 (by have a := h.le; have b := h1.le; unfold len'; rw [codeW_cons] at a; simp at a b; omega)
  have bb : ∀ {o : List (UInt8 × Text)}, (bits o 0 &&& 1 == 1) = (valueOf 101 o).isSome := fun {o} => by
    have q := bit_of 101 1 (masks (101, 1) (by simp)) o
    have k : bits o 0 &&& 1 = 0 ∨ bits o 0 &&& 1 = 1 := by
      have : (bits o 0 &&& 1).toNat = (bits o 0).toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
      rcases Nat.mod_two_eq_zero_or_one (bits o 0).toNat with z | z
      · exact .inl (UInt64.toNat_inj.1 (by rw [this, z]; rfl))
      · exact .inr (UInt64.toNat_inj.1 (by rw [this, z]; rfl))
    cases hv : valueOf 101 o with
    | none => rw [q.2 hv]; rfl
    | some w => rcases k with k | k
                · exact absurd (q.1 k) (by rw [hv]; simp)
                · rw [k]; rfl
  generalize hz : last (len' x) x (past x a) e = z at *
  generalize hq : opts (len' x) x table (past x a) z (lineAt n + 6) (find (len' table) table (lineAt n + 6) 47 + 1) 0 0 = q at *
  let y : UInt64 := if letter n == 102 then but1 (len' x) x q.ops z else z
  let g : UInt64 := if letter n == 103 || letter n == 104 then (if q.xt &&& 1 == 1 || z ≤ q.ops then q.ops else past x q.ops) else q.ops
  let c : UInt64 := if letter n == 102 && y == q.ops then 0 else count (len' x) x g y 0
  have A : about x a e = [letter n, (kindOf n).2.1.toUInt64, (placeOf n).toUInt64, UInt64.ofNat (progOf n), past x a, z, q.ops, if decide (flagsOf n = [] ∧ valuesOf n = []) then past x a else q.ops, q.xt, g, if c == 0 then g else y, c] := by
    unfold about; dsimp only; rw [hj, L.kind, L.bad, L.place, L.prog, L.none, hz, show opts _ _ _ _ _ _ _ _ _ = q from hq]; rfl
  rw [A]
  refine ⟨rfl, rfl, rfl, rfl, h2, h3, ?_⟩
  cases ho : options (flagsOf n) (valuesOf n) [] args with
  | none => rw [ho] at O; exact O
  | some p =>
    obtain ⟨l, ops⟩ := p; rw [ho] at O; obtain ⟨O1, O2⟩ := O
    have sf := options_suffix _ _ _ _ _ _ ho
    have hb : ∀ w ∈ ops, Big w := fun w hw => ha w (sf.subset hw)
    have lz := O1.le
    have nn : Seg x z z [] := Seg.none h.1 (by omega)
    have oo : Seg x q.ops q.ops [] := Seg.none h.1 (by omega)
    have hy : Seg x g y (codeW (namesOf (letter n) l ops)) ∧ (namesOf (letter n) l ops ≠ [] → Seg x y z (codeW (if letter n = 102 then ops.drop (ops.length - 1) else []))) := by
      by_cases k2 : letter n = 102
      · have g1 : g = q.ops := by show (if letter n == 103 || letter n == 104 then _ else _) = _; rw [k2]; rfl
        have y1 : y = but1 (len' x) x q.ops z := by show (if letter n == 102 then _ else _) = _; rw [k2]; rfl
        have nm : namesOf (letter n) l ops = ops.take (ops.length - 1) := by unfold namesOf; rw [k2]; rfl
        rw [g1, y1, nm, if_pos k2]
        by_cases k : ops.length < 2
        · have : ops.take (ops.length - 1) = [] := by rw [show ops.length - 1 = 0 by omega]; rfl
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show len' x ≠ 0 by have := h.le; simp at this; unfold len'; omega)
          rw [this, hm, but1_one O1 hb k]; exact ⟨oo, fun z => absurd rfl z⟩
        · obtain ⟨a, b⟩ := but1_eq ops (len' x) O1 hb (by have := O1.fuel; have := size_ge ops; rw [codeW_len] at *; omega) (by omega)
          exact ⟨a, fun _ => b⟩
      · have y1 : y = z := by show (if letter n == 102 then _ else _) = _; rw [if_neg (by simpa using k2)]
        rw [y1, if_neg k2]; refine ⟨?_, fun _ => nn⟩
        by_cases k3 : letter n = 103 ∨ letter n = 104
        · have g1 : g = if (valueOf 101 l).isSome || z ≤ q.ops then q.ops else past x q.ops := by
            show (if letter n == 103 || letter n == 104 then _ else _) = _; rw [if_pos (by simpa using k3), O2, bb]
          have nm : namesOf (letter n) l ops = if (valueOf 101 l).isSome then ops else ops.drop 1 := by unfold namesOf; rw [if_pos k3]
          rw [g1, nm]
          by_cases k4 : (valueOf 101 l).isSome = true
          · rw [k4]; exact O1
          · rw [if_neg k4]; simp only [Bool.not_eq_true] at k4; rw [k4, Bool.false_or]
            cases ops with
            | nil => rw [if_pos (by rw [Seg.nil_eq O1]; simp)]; exact O1
            | cons w ops => rw [if_neg (by have := O1.pos (codeW_pos _ _); simpa using this)]; rw [codeW_cons] at O1; exact (past_eq O1 (hb w (by simp))).2.1
        · have g1 : g = q.ops := by show (if letter n == 103 || letter n == 104 then _ else _) = _; rw [if_neg (by simpa using k3)]
          have nm : namesOf (letter n) l ops = ops := by unfold namesOf; rw [if_neg k3, if_neg k2]
          rw [g1, nm]; exact O1
    have hb' : ∀ w ∈ namesOf (letter n) l ops, Big w := fun w hw => hb w (by
      unfold namesOf at hw; split at hw
      · split at hw; exact hw; exact List.mem_of_mem_drop hw
      · split at hw; exact List.mem_of_mem_take hw; exact hw)
    have cc : c = UInt64.ofNat (namesOf (letter n) l ops).length := by
      show (if letter n == 102 && y == q.ops then 0 else count (len' x) x g y 0) = _
      split
      · rename_i k; simp only [Bool.and_eq_true, beq_iff_eq] at k
        have g1 : g = q.ops := by show (if letter n == 103 || letter n == 104 then _ else _) = _; rw [k.1]; rfl
        have := hy.1; rw [g1, k.2] at this; have := this.le; rw [codeW_len] at this; have := size_ge (namesOf (letter n) l ops)
        rw [show (namesOf (letter n) l ops).length = 0 by omega]; rfl
      · exact count_eq hy.1 hb'
    have cz : (c == 0) = decide (namesOf (letter n) l ops = []) := by
      have k := hy.1.le; rw [codeW_len] at k; have := size_ge (namesOf (letter n) l ops)
      rw [cc, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← List.length_eq_zero_iff, ← UInt64.toNat_inj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; rfl
    refine ⟨fun k => ?_, O1, O2, by by_cases k : flagsOf n = [] ∧ valuesOf n = [] <;> simp [k] <;> rfl, ?_, cc, fun k => ?_⟩
    · have l1 := h2.le; have l2 := h1.le; have l3 := h.le; have l4 : (codeW ops).length ≤ (codeW args).length := by
        obtain ⟨u, hu⟩ := sf; rw [← hu, codeW_app]; simp
      have k : q.ops = 0 := k; rw [k] at lz; rw [codeW_cons] at l3; simp at l3 l2 lz; have l5 := (past_word h0 bn).le; simp at l5; omega
    · show Seg x g (if c == 0 then g else y) _
      rw [cz]; by_cases k : namesOf (letter n) l ops = []
      · rw [k]; simp only [decide_true, if_true]; exact Seg.none h.1 (by have := hy.1.le; omega)
      · rw [decide_eq_false k]; exact hy.1
    · show Seg x (if c == 0 then g else y) z _
      rw [cz, decide_eq_false k]; exact hy.2 k
end Call
