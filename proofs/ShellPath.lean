-- SPDX-License-Identifier: GPL-2.0-only
import ShellAsk
/-! # nano/next/shell.lean: the word with a `*` in the row: its directory, its pattern, and what is put in its place -/
namespace Script
open Shell (Word Piece State World Cmd Ran Gave)
open Parse (Ok OkW)
/-- behind the last `/` -/
theorem slash_eq (l : Text) : ∀ (n : Nat) {b : Text} {i : UInt64} (k : UInt64), Seg b i (len b) l → l.length ≤ n → (∀ (d p : Text), l = d ++ p → 47 ∉ p → (d = [] → slash n b i k = k) ∧ (∀ d', d = d' ++ [47] → (slash n b i k).toNat = i.toNat + d.length)) := by
  induction l with
  | nil =>
    intro n b i k h _ d p e _
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
    exact ⟨fun _ => by cases n with | zero => rfl | succ n => rw [slash, if_neg h.nil], fun d' z => by simp at z⟩
  | cons c l ih =>
    intro n b i k h hn d p e hp
    obtain ⟨n, rfl⟩ := fuel' hn (by simp); obtain ⟨h1, h2, h3, h4⟩ := h.cons
    rw [slash, if_pos h1, h2]
    cases d with
    | nil =>
      rw [List.nil_append] at e; subst e; simp only [List.mem_cons, not_or] at hp
      refine ⟨fun _ => ?_, fun d' z => by simp at z⟩
      rw [if_neg (by rw [beq_iff_eq, show (47 : UInt64) = (47 : UInt8).toUInt64 from rfl, u8c]; exact Ne.symm hp.1)]
      exact (ih n k h3 (by simpa using hn) [] l rfl hp.2).1 rfl
    | cons c' d =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      refine ⟨by simp, fun d' z => ?_⟩
      have g := ih n (if c.toUInt64 == 47 then i + 1 else k) h3 (by simpa using hn) d p rfl hp
      cases d with
      | nil =>
        have c47 : c = 47 := by cases d' with | nil => simpa using z | cons a d' => simp at z
        rw [g.1 rfl, c47, if_pos (by rfl), h4]; rfl
      | cons a d =>
        obtain ⟨d'', hd⟩ : ∃ d'', a :: d = d'' ++ [47] := by
          cases d' with
          | nil => simp at z
          | cons a' d' => exact ⟨d', (List.cons.inj z).2⟩
        rw [g.2 d'' hd, h4]; simp; omega
theorem codeP47 (a : UInt8 × Bool) : codeP a = 47 ↔ a.1 = 47 := by
  obtain ⟨b, q⟩ := a
  have a1 : ∀ (q : Bool) (b : UInt8), codeP (b, q) = 47 ↔ b = 47 := by intro q; cases q <;> exact allBytes (by decide +kernel)
  exact a1 q b
/-- a word with a `*`, as it stands in the row: `d` its directory, `p` its pattern -/
theorem parts {σ : State} (hv : OkV σ.vars) {w : Word} (h : OkW w ∧ Cmd.starOk.ok w = true) : ∃ d p : Text, (Shell.value σ w).map codeP = d ++ p ∧ Shell.cut σ w = (d, tailP (Shell.value σ w)) ∧ p = (tailP (Shell.value σ w)).map codeP ∧
    (d = [] ∨ ∃ d', d = d' ++ [47]) ∧ 47 ∉ p ∧ (∀ b ∈ d, big b) ∧ 0 ∉ p ∧ d.length + p.length = (Shell.value σ w).length := by
  obtain ⟨d, e, e1, e2⟩ := tail_split (Shell.value σ w)
  have f := dir_flat h.2 e e1
  have c : (Shell.value σ w).take ((Shell.value σ w).length - (tailP (Shell.value σ w)).length) = d := by
    have g : ∀ v : List (UInt8 × Bool), v = d ++ tailP v → v.take (v.length - (tailP v).length) = d := fun v z => by
      have l := congrArg List.length z; rw [List.length_append] at l
      rw [show v.length - (tailP v).length = d.length by omega]; generalize tailP v = p at z; rw [z]; exact List.take_left
    exact g _ e
  refine ⟨d.map (·.1), (tailP (Shell.value σ w)).map codeP, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · conv => lhs; rw [e]
    rw [List.map_append, star_flat f]
  · show (((Shell.value σ w).map (·.1)).take _, _) = _
    rw [← List.map_take]; exact Prod.ext (congrArg (List.map (·.1)) c) rfl
  · rcases e1 with rfl | ⟨d', q, rfl⟩; exact .inl rfl; exact .inr ⟨d'.map (·.1), by simp⟩
  · intro z; obtain ⟨a, ha, z⟩ := List.mem_map.1 z; exact e2 a ha ((codeP47 a).1 z)
  · intro b hb; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb; exact value_big hv h.1 a (by rw [e]; exact List.mem_append_left _ ha)
  · intro z; obtain ⟨a, ha, z⟩ := List.mem_map.1 z
    have b := value_big hv h.1 a (by rw [e]; exact List.mem_append_right _ ha)
    have a1 : ∀ (q : Bool) (b : UInt8), (32 ≤ b ∨ b = 10) → codeP (b, q) ≠ 0 := by intro q; cases q <;> exact allBytes (by decide +kernel)
    exact a1 a.2 a.1 b z
  · have := congrArg List.length e; simp only [List.length_append, List.length_map] at this ⊢; omega
/-- it stays as it was typed -/
theorem typed_eq (v : List (UInt8 × Bool)) (hb : ∀ a ∈ v, big a.1) : ∀ (n : Nat) {b : Text} {i : UInt64} (o : Text), Seg b i (len b) (v.map codeP) → v.length ≤ n → typed n b i o = o ++ v.map (·.1) := by
  induction v with
  | nil => intro n b i o h _; cases n with | zero => simp [typed] | succ n => rw [typed, if_neg h.nil]; simp
  | cons a v ih =>
    intro n b i o h hn; obtain ⟨n, rfl⟩ := fuel' hn (by simp); obtain ⟨h1, h2, h3, -⟩ := Seg.cons h
    have a1 : ∀ (q : Bool) (b : UInt8), (32 ≤ b ∨ b = 10) → (if (codeP (b, q)).toUInt64 == 1 then 42 else if (codeP (b, q)).toUInt64 == 2 then 63 else (codeP (b, q)).toUInt64) = b.toUInt64 := by
      intro q; cases q <;> exact allBytes (by decide +kernel)
    rw [typed, if_pos h1, h2, a1 a.2 a.1 (hb a (by simp)), ih (fun a h => hb a (by simp [h])) n _ h3 (by simpa using hn), put_eq, u8]; simp
theorem names_eq (l : List Text) (h : ∀ a ∈ l, 10 ∉ a) : ∀ (n : Nat) {x : Text} {i e : UInt64} (o : Text), Seg x i e (l.flatMap (· ++ [10])) → (l.flatMap (· ++ [10])).length ≤ n → names n x i e o = o ++ codeOs (l.map .text) := by
  have one : ∀ (a : Text), ∀ (n : Nat) {x : Text} {i e : UInt64} (o : Text), Seg x i e a → a.length ≤ n → names n x i e o = o ++ a.map fun b => if b = 10 then 15 else b := by
    intro a; induction a with
    | nil => intro n x i e o h _; cases n with | zero => simp [names] | succ n => rw [names, if_neg h.nil]; simp
    | cons b a ih =>
      intro n x i e o h hn; obtain ⟨n, rfl⟩ := fuel' hn (by simp); obtain ⟨h1, h2, h3, -⟩ := Seg.cons h
      rw [names, if_pos h1, h2, ih n _ h3 (by simpa using hn), put_eq]
      have : (if b.toUInt64 == 10 then 15 else b.toUInt64).toUInt8 = if b = 10 then 15 else b := by
        have a : ∀ b : UInt8, (if b.toUInt64 == 10 then 15 else b.toUInt64).toUInt8 = if b = 10 then 15 else b := allBytes (by decide +kernel)
        exact a b
      rw [this]; simp
  intro n x i e o s hn; rw [one _ n o s hn]; congr 1
  clear s hn
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.map_cons]
    have : codeOs (.text a :: l.map .text) = (a ++ [15]) ++ codeOs (l.map .text) := rfl
    have ma : a.map (fun b => if b = 10 then 15 else b) = a := by
      refine (List.map_congr_left fun b hb => ?_).trans (List.map_id a); exact if_neg fun z : b = 10 => h a (by simp) (z ▸ hb)
    rw [this, List.map_append, ma]; congr 1
    exact ih fun a h' => h a (by simp [h'])
/-- more names than fit: too long, whatever they are -/
theorem names_long : ∀ (n : Nat) (x : Text) (i e : UInt64) (o : Text), e.toNat < 2 ^ 40 → i.toNat ≤ e.toNat → (names n x i e o).length = o.length + min n (e.toNat - i.toNat) := by
  intro n; induction n with
  | zero => intro x i e o _ _; simp [names]
  | succ n ih =>
    intro x i e o he hi; rw [names]
    by_cases q : i < e
    · have q' := (UInt64.lt_iff_toNat_lt).1 q
      have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
      rw [if_pos q, ih _ _ _ _ he (by omega), i1, put_eq]; simp; omega
    · rw [UInt64.lt_iff_toNat_lt] at q; rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; exact q)]; omega
/-- the row of words says which words they are -/
theorem codeOs_inj (a : List Out) : ∀ b : List Out, (∀ i ∈ a, OkO true i) → (∀ i ∈ b, OkO true i) → codeOs a = codeOs b → a = b := by
  have nil : ∀ i o, codeOs (i :: o) ≠ [] := fun i o z => by cases i <;> simp [codeOs, codeO] at z
  have sg : ∀ c : UInt8, (c = 11 ∨ c = 21) → ¬ big c ∧ c ≠ 15 := fun c h => by rcases h with rfl | rfl <;> simp [big]
  have ts : ∀ (c : UInt8) (t : Text) (o o' : Text), (c = 11 ∨ c = 21) → (∀ b ∈ t, big b) → [c] ++ o = (t ++ [15]) ++ o' → False := fun c t o o' h ht e => by
    cases t with
    | nil => simp at e; exact (sg c h).2 e.1
    | cons d t => simp at e; exact (sg c h).1 (e.1 ▸ ht d (by simp))
  have cut : ∀ (s t o o' : Text), (∀ b ∈ s, big b) → (∀ b ∈ t, big b) → (s ++ [15]) ++ o = (t ++ [15]) ++ o' → s = t ∧ o = o' := by
    intro s; induction s with
    | nil => intro t o o' _ ht e; cases t with
             | nil => simpa using e
             | cons d t => simp at e; exact absurd (ht d (by simp)) (by rw [← e.1]; simp [big])
    | cons c s ih => intro t o o' hs ht e; cases t with
                     | nil => simp at e; exact absurd (hs c (by simp)) (by rw [e.1]; simp [big])
                     | cons d t => simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨g1, g2⟩ := ih t o o' (fun b h => hs b (by simp [h])) (fun b h => ht b (by simp [h])) e.2; exact ⟨by rw [e.1, g1], g2⟩
  induction a with
  | nil => intro b _ _ e; cases b with | nil => rfl | cons i b => exact absurd e.symm (nil i b)
  | cons i a ih =>
    intro b ha hb e; cases b with
    | nil => exact absurd e (nil i a)
    | cons j b =>
      have h1 := ha i (by simp); have h2 := hb j (by simp)
      have e : codeO i ++ codeOs a = codeO j ++ codeOs b := e
      have ih := ih b (fun i h => ha i (by simp [h])) (fun i h => hb i (by simp [h]))
      cases i with
      | sign c => cases j with
        | sign d => simp [codeO] at e; rw [e.1, ih e.2]
        | text t => exact (ts c t _ _ h1.2 h2 e).elim
      | text s => cases j with
        | sign d => exact (ts d s _ _ h2.2 h1 e.symm).elim
        | text t => obtain ⟨g1, g2⟩ := cut s t _ _ h1 h2 e; rw [g1, ih g2]
/-- one word with a `*`, when its directory is known -/
theorem expand_star (W : World) (σ : State) (n : Nat) {w : Word} (ns : Shell.noStar w = false) (sz : n + (Shell.value σ w).length + 1 ≤ 60000) {nm : List Text} {k : Nat} (hn : W.names (Shell.cut σ w).1 = some (nm, k)) {σ1 : State} (hp : Shell.pay σ k = .ok σ1) (hf : ∀ a, Shell.found W σ1 w a = Shell.found W σ w a) :
    Shell.expand W σ n w = if Shell.found W σ w nm = [] then .ok ([Shell.flat σ w], σ1) else if (Shell.found W σ w nm).any (·.head? = some 45) then .error (reason 8, σ1) else
      if Shell.room < n + Shell.size (Shell.found W σ w nm) then .error (Shell.many, σ1) else .ok (Shell.found W σ w nm, σ1) := by
  have fl : (Shell.flat σ w).length = (Shell.value σ w).length := by simp [Shell.flat]
  rw [Shell.expand]; dsimp only
  rw [if_neg (by rw [fl]; show ¬ 60000 < _; omega), ns, if_neg (by decide), hn]; dsimp only
  rw [hp]; simp only [bind, Except.bind]; rw [hf]; rfl
end Script
