-- SPDX-License-Identifier: GPL-2.0-only
import Output
/-! # nano/step.lean reads a command as the specification does: line -> tape = `parse` -/
namespace Step
/-- a command with its words in the order they stand in the line; `true`: the file behind `<` -/
structure ICmd where
  tool : Text
  items : List (Bool × Text)
def add (c : Command) (i : Bool × Text) : Command := if i.1 then { c with file := some i.2 } else { c with args := c.args ++ [i.2] }
def ICmd.cmd (c : ICmd) : Command := c.items.foldl add ⟨c.tool, [], none⟩
def encItems (l : List (Bool × Text)) : List UInt8 := l.flatMap fun i => (if i.1 then 2 else 1) :: i.2
def ICmd.enc (c : ICmd) : List UInt8 := 3 :: c.tool ++ encItems c.items
def tapeOf (cs : List ICmd) : List UInt8 := cs.flatMap ICmd.enc
def fileCount (l : List (Bool × Text)) : Nat := (l.filter (·.1)).length

/-! ## Tokens: which lists are commands (`k`: 1 a word, 2 a file, 3 a tool must or may come; `f`: a `<` is allowed), and their tape -/
def gram (f : Bool) (k : Nat) : List Token → Bool
  | [] => k == 1
  | .word _ :: l => gram f 1 l
  | .less :: l => k == 1 && f && gram false 2 l
  | .pipe :: l => k == 1 && gram false 3 l
def encT (k : UInt8) : List Token → List UInt8
  | [] => []
  | .word w :: l => k :: w ++ encT 1 l
  | .less :: l => encT 2 l
  | .pipe :: l => encT 3 l
def isPipe (t : Token) : Bool := t == .pipe
theorem split_cons (t : Token) (l : List Token) : ∃ s r, l.splitOnP isPipe = s :: r ∧ (t :: l).splitOnP isPipe = if isPipe t then [] :: s :: r else (t :: s) :: r := by
  cases h : l.splitOnP isPipe with
  | nil => exact absurd h (by simp)
  | cons s r => refine ⟨s, r, rfl, ?_⟩; rw [List.splitOnP_cons_eq_if_modifyHead]; split <;> simp [h]
/-- a command `c` that goes on with the tokens up to the next `|`, and the commands behind it; `first`: it is the first of the line, the only one that may have a file -/
def behind (first : Bool) (c : Command) (segs : List (List Token)) : Option (Command × List Command) :=
  match segs with
  | [] => none
  | s :: r => (command.go s c).bind fun c' => (r.mapM command).bind fun cs => if (first || c'.file.isNone) && cs.all (·.file.isNone) then some (c', cs) else none
theorem go_file (s : List Token) : ∀ c c' : Command, command.go s c = some c' → c.file.isSome = true → c'.file.isSome = true := by
  intro c; fun_induction command.go s c <;> intro c' h hc
  · simp at h; subst h; exact hc
  · rename_i ih; exact ih c' h hc
  · rename_i ih; exact ih c' h rfl
  · simp at h
  · simp at h
theorem behind_eq (m : Nat) : ∀ (T : List Token) (first : Bool) (c : Command), T.length ≤ m → (first || c.file.isNone) = true →
    if gram (first && c.file.isNone) 1 T = true then ∃ its cs, behind first c (T.splitOnP isPipe) = some (its.foldl add c, cs.map ICmd.cmd) ∧ encT 1 T = encItems its ++ tapeOf cs ∧ fileCount its ≤ (first && c.file.isNone).toNat ∧ (∀ d ∈ cs, fileCount d.items = 0) ∧
        (∀ w : Text, w ∈ its.map (·.2) ++ cs.flatMap (fun d => d.tool :: d.items.map (·.2)) → .word w ∈ T)
    else behind first c (T.splitOnP isPipe) = none := by
  induction m with
  | zero =>
    intro T first c h hc; cases T with
    | cons => simp at h
    | nil => rw [if_pos (show gram _ 1 [] = true from rfl)]; exact ⟨[], [], by cases first <;> simp_all [behind, command.go], rfl, by simp [fileCount], by simp, by simp⟩
  | succ m ih =>
    intro T first c hl hc
    match T with
    | [] => rw [if_pos (show gram _ 1 [] = true from rfl)]; exact ⟨[], [], by cases first <;> simp_all [behind, command.go], rfl, by simp [fileCount], by simp, by simp⟩
    | .word a :: T =>
      obtain ⟨s, r, h1, h2⟩ := split_cons (.word a) T
      have := ih T first { c with args := c.args ++ [a] } (by simpa using hl) hc
      rw [h2]; simp only [show isPipe (.word a) = false by rfl, Bool.false_eq_true, if_false]
      have e : behind first c ((.word a :: s) :: r) = behind first { c with args := c.args ++ [a] } (T.splitOnP isPipe) := by rw [h1]; rfl
      rw [e, gram]; simp only at this; split
      · rename_i hg; rw [if_pos hg] at this; obtain ⟨its, cs, k1, k2, k3, k4, k5⟩ := this
        refine ⟨(false, a) :: its, cs, k1, by rw [encT, k2]; simp [encItems], by simpa [fileCount] using k3, k4, fun w hw => ?_⟩
        simp only [List.map_cons, List.cons_append, List.mem_cons] at hw ⊢
        rcases hw with hw | hw
        · exact .inl (by rw [hw])
        · exact .inr (k5 w hw)
      · rename_i hg; rw [if_neg hg] at this; exact this
    | .pipe :: T =>
      obtain ⟨s, r, h1, h2⟩ := split_cons .pipe T
      rw [h2, if_pos (show isPipe .pipe = true from rfl), gram]; simp only [BEq.rfl, Bool.true_and]
      match T with
      | [] => simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp [gram, behind, command.go, command]
      | .pipe :: T =>
        obtain ⟨s', r', _, h4⟩ := split_cons .pipe T; rw [h4, if_pos (by rfl)] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1
        simp [gram, behind, command.go, command]
      | .less :: T =>
        obtain ⟨s', r', _, h4⟩ := split_cons .less T; rw [h4, if_neg (by decide)] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1
        simp [gram, behind, command.go, command]
      | .word t :: T =>
        obtain ⟨s', r', h3, h4⟩ := split_cons (.word t) T; rw [h4, if_neg (by simp [isPipe])] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1
        have := ih T false ⟨t, [], none⟩ (by simp at hl; omega) rfl
        rw [h3] at this; simp only [Bool.false_and, behind, Bool.false_or] at this
        rw [gram]; split
        · rename_i hg; rw [if_pos hg] at this; obtain ⟨its, cs, k1, k2, k3, k4, k5⟩ := this
          refine ⟨[], ⟨t, its⟩ :: cs, ?_, by rw [encT, encT, k2]; simp [encItems, tapeOf, ICmd.enc], by simp [fileCount], ?_, fun w hw => ?_⟩
          · simp only [behind, command.go, Option.bind_some, List.mapM_cons, command]
            cases g1 : command.go s' ⟨t, [], none⟩ with
            | none => simp [g1] at k1
            | some c' => cases g2 : r'.mapM command with
              | none => simp [g1, g2] at k1
              | some ds =>
                simp only [g1, g2, Option.bind_some] at k1; split at k1
                · rename_i g
                  have k6 := congrArg Prod.snd (Option.some.inj k1); have k1 := congrArg Prod.fst (Option.some.inj k1); dsimp only at k1 k6
                  have g : (c' :: ds).all (·.file.isNone) = true := g
                  show (if (first || c.file.isNone) && (c' :: ds).all (·.file.isNone) then some (c, c' :: ds) else none) = _
                  rw [hc, g, k1, k6]; rfl
                · simp at k1
          · intro d hd; rcases List.mem_cons.1 hd with rfl | hd
            · simpa using k3
            · exact k4 d hd
          · simp only [List.map_nil, List.nil_append, List.flatMap_cons, List.cons_append, List.mem_cons, reduceCtorEq, false_or] at hw ⊢
            rcases hw with hw | hw
            · exact .inl (by rw [hw])
            · exact .inr (k5 w hw)
        · rename_i hg; rw [if_neg hg] at this
          simp only [behind, command.go, Option.bind_some, List.mapM_cons, command]
          cases g1 : command.go s' ⟨t, [], none⟩ with
          | none => simp
          | some c' => cases g2 : r'.mapM command with
            | none => simp
            | some ds => simp only [g1, g2, Option.bind_some] at this; split at this
                         · simp at this
                         · rename_i g; simp at g ⊢; intro _ z; exact g z
    | .less :: T =>
      obtain ⟨s, r, h1, h2⟩ := split_cons .less T
      rw [h2, if_neg (show ¬ isPipe .less = true by decide), gram]; simp only [BEq.rfl, Bool.true_and]
      match T with
      | [] => simp at h1; obtain ⟨rfl, rfl⟩ := h1; simp [gram, behind, command.go]
      | .pipe :: T =>
        obtain ⟨s', r', _, h4⟩ := split_cons .pipe T; rw [h4, if_pos (by rfl)] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1
        simp [gram, behind, command.go]
      | .less :: T =>
        obtain ⟨s', r', _, h4⟩ := split_cons .less T; rw [h4, if_neg (by decide)] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1
        simp [gram, behind, command.go]
      | .word p :: T =>
        obtain ⟨s', r', h3, h4⟩ := split_cons (.word p) T; rw [h4, if_neg (by simp [isPipe])] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1
        rw [gram]
        by_cases hf : c.file.isNone = true
        · have e : behind first c ((.less :: .word p :: s') :: r') = behind first { c with file := some p } (T.splitOnP isPipe) := by rw [h3]; simp only [behind, command.go, hf, if_true]
          rw [e]
          cases first with
          | true =>
            have := ih T true { c with file := some p } (by simp at hl; omega) rfl
            simp only [Option.isNone_some, Bool.and_false, hf, Bool.and_true, Bool.true_and] at this ⊢
            split
            · rename_i hg; rw [if_pos hg] at this; obtain ⟨its, cs, k1, k2, k3, k4, k5⟩ := this
              refine ⟨(true, p) :: its, cs, k1, by rw [encT, encT, k2]; simp [encItems], by simp [fileCount] at k3 ⊢; exact k3, k4, fun w hw => ?_⟩
              simp only [List.map_cons, List.cons_append, List.mem_cons, reduceCtorEq, false_or] at hw ⊢
              rcases hw with hw | hw
              · exact .inl (by rw [hw])
              · exact .inr (k5 w hw)
            · rename_i hg; rw [if_neg hg] at this; exact this
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, if_false, h3, behind, Bool.false_or]
            cases g1 : command.go s' { c with file := some p } with
            | none => rfl
            | some c' => have := go_file _ _ _ g1 rfl; cases r'.mapM command <;> simp; intro z; simp [z] at this
        · simp only [hf, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, behind, command.go]; rfl

/-- `parse`, said with tokens -/
theorem parse_tokens (l : Text) : parse l = (tokens false none l).bind fun T => if T = [] then some [] else match T with
    | .word t :: T => (behind true ⟨t, [], none⟩ (T.splitOnP isPipe)).map fun p => p.1 :: p.2
    | _ => none := by
  unfold parse; congr 1; funext T; split
  · rfl
  · rw [show (fun x : Token => x == .pipe) = isPipe from rfl]
    match T with
    | [] => rename_i h; exact absurd rfl h
    | .word t :: T =>
      obtain ⟨s, r, h1, h2⟩ := split_cons (.word t) T
      rw [h2, if_neg (by simp [isPipe])]; dsimp only; rw [h1]; simp only [behind, List.mapM_cons, command, Bool.true_or, Bool.true_and]
      cases command.go s ⟨t, [], none⟩ <;> simp
      cases r.mapM command <;> simp [Option.filter]
    | .pipe :: T => obtain ⟨s, r, h1, h2⟩ := split_cons .pipe T; rw [h2, if_pos (by rfl)]; simp [command, Option.filter]
    | .less :: T => obtain ⟨s, r, h1, h2⟩ := split_cons .less T; rw [h2, if_neg (by decide)]; simp [command, Option.filter]
end Step
