-- SPDX-License-Identifier: GPL-2.0-only
import ShellWord
/-! # nano/next/shell.lean: the words of a pipeline or of a `for`, up to one with a `*`
What is on the tape is a list of signs and words (`In`); what comes of it is a list of signs and texts (`Out`). `fill` says what `Shell.words` and `Shell.allWords` say, for both alike. -/
namespace Script
open Shell (Word Piece State World)
open Parse (Ok OkW)
inductive In where | sign (b : UInt8) | word (w : Word)
inductive Out where | sign (b : UInt8) | text (t : Text)
def codeI : In → Text | .sign b => [b] | .word w => Shell.wordCode w
def codeO : Out → Text | .sign b => [b] | .text t => t ++ [15]
def codeOs (o : List Out) : Text := o.flatMap codeO
def fill (W : World) (σ : State) (o : List Out) : List In → Except (Text × State) (List Out × State)
  | [] => .ok (o, σ)
  | .sign b :: l => if Shell.room < (codeOs o).length + 1 then .error (Shell.many, σ) else fill W σ (o ++ [.sign b]) l
  | .word w :: l => do let (a, σ) ← Shell.expand W σ (codeOs o).length w; fill W σ (o ++ a.map .text) l
/-- `g`: there may be signs, as in a pipeline -/
def OkI (g : Bool) : In → Prop | .sign b => g = true ∧ (b = 11 ∨ b = 21) | .word w => OkW w ∧ Shell.Cmd.starOk.ok w = true
def OkO (g : Bool) : Out → Prop | .sign b => g = true ∧ (b = 11 ∨ b = 21) | .text t => ∀ b ∈ t, big b
theorem digits_big (n : Nat) : ∀ b ∈ digits n, big b := by
  have one : ∀ k, k < 10 → big (48 + k).toUInt8 := by unfold big; decide
  induction n using digits.induct with
  | case1 k h => rw [digits, if_pos h]; simpa using one k h
  | case2 k h ih => rw [digits, if_neg h]; intro b hb; rcases List.mem_append.1 hb with hb | hb; exact ih b hb; rw [List.mem_singleton.1 hb]; exact one _ (Nat.mod_lt _ (by decide))
theorem flat_big {σ : State} (hv : OkV σ.vars) {w : Word} (h : OkW w) : ∀ b ∈ Shell.flat σ w, big b := by
  intro b hb; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb; obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp; have ok := h q hq
  cases q with
  | quote => cases hp
  | lit c z =>
    rw [List.mem_singleton.1 hp]; cases z with
    | true => exact ok
    | false => exact .inl (Parse.plain1 c ok)
  | var a =>
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp; rw [lookup_eq] at hc
    rcases drop_cases σ.vars a with ⟨k, -⟩ | ⟨u, r, k⟩ <;> rw [k] at hc
    · cases hc
    · exact hv.value (a, u) (mem_drop (a := a) (by rw [k]; simp)) c hc
  | status => obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp; exact digits_big _ c hc
theorem star_flat {l : List (UInt8 × Bool)} (h : l.any star = false) : l.map codeP = l.map (·.1) := by
  refine List.map_congr_left fun p hp => ?_
  have := (List.any_eq_false.1 h) p hp; obtain ⟨b, q⟩ := p
  cases q <;> simp_all [star, codeP]
theorem star_word (σ : State) (w : Word) : (Shell.value σ w).any star = !Shell.noStar w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [value_cons, List.any_append, ih, show Shell.noStar (p :: w) = (Shell.noStar [p] && Shell.noStar w) by simp [Shell.noStar], Bool.not_and]; congr 1
    cases p with
    | quote => rfl
    | lit b q => simp only [Shell.value, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.any_cons, List.any_nil, Bool.or_false, Shell.noStar, List.all_cons, List.all_nil, Bool.and_true, star]; cases q <;> by_cases b = 42 <;> by_cases b = 63 <;> simp_all
    | var a => simp only [Shell.value, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [star_true]; rfl
    | status => simp only [Shell.value, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rw [star_true]; rfl
theorem codeOs_app (a b : List Out) : codeOs (a ++ b) = codeOs a ++ codeOs b := by simp [codeOs]
theorem room_iff (n : Nat) (h : n < 2 ^ 32) (u : UInt64) (hu : u.toNat = n) : (room < u) ↔ Shell.room < n := by rw [UInt64.lt_iff_toNat_lt, hu]; exact Iff.rfl
theorem len1 (o : List UInt8) (h : o.length < 2 ^ 32) : (len o + 1).toNat = o.length + 1 := by rw [UInt64.toNat_add, Parse.len_eq h]; exact Nat.mod_eq_of_lt (by simp; omega)
/-- what `row` leaves, for the words `l` and the sign `c` behind them -/
def Filled (g : Bool) (x : List UInt8) (e : UInt64) (σ : State) (s : S) (o : List Out) (l : List In) (c : UInt8) (r : List UInt8) (s' : S) : Prop :=
  (∃ o' p, s' = { s with ex := 0, p := p, r := codeOs o' } ∧ Seg x p e (c :: r) ∧ (codeOs o').length ≤ 60000 ∧ (∀ i ∈ o', OkO g i) ∧ ∀ W, fill W σ o l = .ok (o', σ)) ∨
  (s'.ex = 5 ∧ s'.v = s.v ∧ ∀ W, fill W σ o l = .error (Shell.many, σ)) ∨
  (∃ w l' o' p, s' = { s with ex := 2, p := p, q := len (codeOs o'), r := codeOs o' ++ (Shell.value σ w).map codeP } ∧ s.p.toNat ≤ p.toNat ∧ Seg x p e (l'.flatMap codeI ++ c :: r) ∧ Shell.noStar w = false ∧ (OkW w ∧ Shell.Cmd.starOk.ok w = true) ∧ (∀ i ∈ l', OkI g i) ∧ (∀ i ∈ o', OkO g i) ∧
    (codeOs o').length + (Shell.value σ w).length + 1 ≤ 60000 ∧ ∀ W, fill W σ o l = fill W σ o' (.word w :: l'))
theorem row_eq {sg : Bool} {x : List UInt8} {e : UInt64} {σ : State} (hv : OkV σ.vars) (hl : (codeV σ.vars).length ≤ 60000) {c : UInt8} (hc : c = 22 ∨ c = 31) (r : List UInt8) (l : List In) :
    ∀ (n : Nat) (s : S) (o : List Out), (∀ i ∈ l, OkI sg i) → (∀ i ∈ o, OkO sg i) → s.v = codeV σ.vars → s.st = σ.status.toUInt64 → s.r = codeOs o → (codeOs o).length ≤ 60000 → Seg x s.p e (l.flatMap codeI ++ c :: r) → l.length < n →
    Filled sg x e σ s o l c r (row n x s) := by
  induction l with
  | nil =>
    intro n s o _ oo _ _ h1 h2 h hn; obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨-, k, -, -⟩ := Seg.cons h
    have : row (n + 1) x s = { s with ex := 0 } := by rw [row, k, if_pos (by rcases hc with rfl | rfl <;> rfl)]
    rw [this]; exact .inl ⟨o, s.p, by rw [← h1], h, h2, oo, fun W => rfl⟩
  | cons i l ih =>
    intro n s o ok oo sv ss h1 h2 h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    have ok' := fun j hj => ok j (List.mem_cons_of_mem i hj)
    have ok1 := ok i List.mem_cons_self
    have hn' : l.length < n := by simpa using hn
    cases i with
    | sign b =>
      obtain ⟨-, k, k2, -⟩ := Seg.cons (b := b) (l := l.flatMap codeI ++ c :: r) (h.of_eq (by simp [codeI]))
      have b1 : (b.toUInt64 == 22 || b.toUInt64 == 31) = false ∧ (b.toUInt64 != 12) = true := by rcases ok1.2 with rfl | rfl <;> exact ⟨rfl, rfl⟩
      have e1 : put s.r b.toUInt64 = codeOs (o ++ [.sign b]) := by rw [put_eq, u8, h1, codeOs_app]; rfl
      have l1 : (codeOs (o ++ [.sign b])).length = (codeOs o).length + 1 := by rw [codeOs_app]; simp [codeOs, codeO]
      rw [row, k, if_neg (by rw [b1.1]; decide), if_pos b1.2]; dsimp only; rw [e1]
      by_cases q : Shell.room < (codeOs o).length + 1
      · rw [if_pos ((room_iff _ (by omega) _ (Parse.len_eq (by omega))).2 (by rw [l1]; exact q))]
        exact .inr (.inl ⟨rfl, rfl, fun W => by rw [fill, if_pos q]⟩)
      · rw [if_neg (fun z => q (l1 ▸ (room_iff _ (by omega) _ (Parse.len_eq (by omega))).1 z))]
        have up : s.p.toNat ≤ (s.p + 1).toNat := by have := h.le; have := k2.le; simp only [List.length_append, List.flatMap_cons, codeI, List.length_cons, List.length_nil] at *; omega
        have g := ih n { s with p := s.p + 1, r := codeOs (o ++ [.sign b]) } (o ++ [.sign b]) ok' (by intro i hi; rcases List.mem_append.1 hi with hi | hi; exact oo i hi; rw [List.mem_singleton.1 hi]; exact ok1) sv ss rfl (by rw [l1]; exact Nat.le_of_not_lt q) k2 hn'
        have f : ∀ W, fill W σ o (.sign b :: l) = fill W σ (o ++ [.sign b]) l := fun W => by rw [fill, if_neg q]
        rcases g with ⟨o', p, g, g'⟩ | ⟨g, g', g2⟩ | ⟨w, l', o', p, g, g'⟩
        · exact .inl ⟨o', p, g, by simpa only [f] using g'⟩
        · exact .inr (.inl ⟨g, g', by simpa only [f] using g2⟩)
        · exact .inr (.inr ⟨w, l', o', p, g, Nat.le_trans up g'.1, by simpa only [f] using g'.2⟩)
    | word w =>
      obtain ⟨-, k, k2, -⟩ := Seg.cons (b := 12) (l := w.flatMap Piece.code ++ 15 :: (l.flatMap codeI ++ c :: r)) (h.of_eq (by simp [codeI, Shell.wordCode]))
      rw [row, k, if_neg (by decide), if_neg (by decide)]; dsimp only; rw [h1, sv, ss]
      have g := word_eq hv hl w ok1.1 (len' x) (s.p + 1) 0 (codeOs o) _ k2 (by have := k2.fuel; simp at this ⊢; omega) (by omega)
      dsimp only at g; generalize word (len' x) x (s.p + 1) σ.status.toUInt64 (codeV σ.vars) 0 (codeOs o) = y at *
      have fl : (Shell.flat σ w).length = (Shell.value σ w).length := by simp [Shell.flat]
      have big : Shell.room < (codeOs o).length + (Shell.flat σ w).length + 1 → ∀ W, fill W σ o (.word w :: l) = .error (Shell.many, σ) := fun q W => by
        rw [fill, Shell.expand]; dsimp only; rw [if_pos q]; rfl
      have over : 60000 < y.o.length + 1 → y.o.length ≤ 200000 → (codeOs o).length + (Shell.value σ w).length + 1 > 60000 → Filled sg x e σ s o (.word w :: l) c r
          (if room < len y.o + 1 then { s with ex := 5, r := y.o } else if y.f == 1 then { s with p := y.i, q := len (codeOs o), ex := 2, r := y.o } else row n x { s with p := y.i, r := put y.o 15 }) := fun a b c => by
        rw [if_pos (by rw [room_iff _ (by omega) _ (len1 y.o (by omega))]; exact a)]
        exact .inr (.inl ⟨rfl, rfl, big (by rw [fl]; exact c)⟩)
      rw [← sv, ← ss]
      split at g
      case isFalse z => simp at z; exact over (by omega) g.2 (by omega)
      next z =>
      obtain ⟨g1, g2, g3⟩ := g
      have yl : y.o.length = (codeOs o).length + (Shell.value σ w).length := by rw [g1]; simp
      by_cases q0 : 60000 < y.o.length + 1
      · exact over q0 (by simp at z; omega) (by omega)
      rw [if_neg (by rw [room_iff _ (by omega) _ (len1 y.o (by omega))]; exact q0)]; rw [star_word] at g3
      have up : s.p.toNat ≤ y.i.toNat := by have := h.le; have := g2.le; simp only [List.length_append, List.flatMap_cons] at *; omega
      by_cases ns : Shell.noStar w = true
      · rw [g3, ns, if_neg (by decide)]
        have e1 : put y.o 15 = codeOs (o ++ [.text (Shell.flat σ w)]) := by
          rw [g1, star_flat (by rw [star_word, ns]; rfl), codeOs_app]; simp [codeOs, codeO, Shell.flat, put_eq]
        have l1 : (codeOs (o ++ [.text (Shell.flat σ w)])).length = y.o.length + 1 := by rw [← e1]; simp [put_eq]
        rw [e1]
        have f : ∀ W, fill W σ o (.word w :: l) = fill W σ (o ++ [.text (Shell.flat σ w)]) l := fun W => by
          rw [fill, Shell.expand]; dsimp only; rw [if_neg (by rw [fl]; show ¬ 60000 < _; omega), if_pos ns]; rfl
        have g := ih n { s with p := y.i, r := codeOs (o ++ [.text (Shell.flat σ w)]) } _ ok' (by intro i hi; rcases List.mem_append.1 hi with hi | hi; exact oo i hi; rw [List.mem_singleton.1 hi]; exact flat_big hv ok1.1) sv ss rfl (by omega) g2 hn'
        rcases g with ⟨o', p, g, g'⟩ | ⟨g, g', g2⟩ | ⟨w, l', o', p, g, g'⟩
        · exact .inl ⟨o', p, g, by simpa only [f] using g'⟩
        · exact .inr (.inl ⟨g, g', by simpa only [f] using g2⟩)
        · exact .inr (.inr ⟨w, l', o', p, g, Nat.le_trans up g'.1, by simpa only [f] using g'.2⟩)
      · rw [g3, Bool.eq_false_iff.2 ns, if_pos (by decide)]
        exact .inr (.inr ⟨w, l, o, y.i, by rw [g1], up, g2, Bool.eq_false_iff.2 ns, ok1, ok', oo, by omega, fun W => rfl⟩)
