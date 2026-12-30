-- SPDX-License-Identifier: GPL-2.0-only
import ShellRow
/-! # nano/next/shell.lean: what the rest of the tape means
Behind a place on the tape stand the commands that are still to do, and the ends of those that are open. That is the list `K`; `runK` says what it does, with `Shell.run`. One sign of the tape is one step along this list. -/
namespace Script
open Shell (Word Piece State World Cmd Simple End)
open Parse (Ok OkW FineC FineS)
/-- `Parse.FineC`, and behind a `*` or `?` no `/` and no variable, as `Shell.read` sees to -/
def Fit : Cmd → Prop
  | .pipe l => l ≠ [] ∧ ∀ c ∈ l, FineS c ∧ ∀ w ∈ c.words, Cmd.starOk.ok w = true
  | .set x w => Shell.isName x = true ∧ OkW w
  | .then' a b | .and a b | .or a b => Fit a ∧ Fit b
  | .cond c a b => Fit c ∧ Fit a ∧ Fit b
  | .each x l a => Shell.isName x = true ∧ (∀ w ∈ l, OkW w ∧ Cmd.starOk.ok w = true) ∧ Fit a
  | _ => True
theorem Fit.fine {c : Cmd} (h : Fit c) : FineC c := by
  induction c with
  | pipe l => exact ⟨h.1, fun c hc => (h.2 c hc).1⟩
  | set y w => exact h
  | nothing => trivial
  | blank => trivial
  | then' a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | and a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | or a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | cond c a b ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | each y l a iha => exact ⟨h.1, fun w hw => (h.2.1 w hw).1, iha h.2.2⟩
theorem fit_of {c : Cmd} (h : FineC c) (h' : c.starOk = true) : Fit c := by
  induction c with
  | pipe l => simp only [Cmd.starOk, List.all_eq_true] at h'; exact ⟨h.1, fun c hc => ⟨h.2 c hc, h' c hc⟩⟩
  | set y w => exact h
  | nothing => trivial
  | blank => trivial
  | then' a b iha ihb => simp only [Cmd.starOk, Bool.and_eq_true] at h'; exact ⟨iha h.1 h'.1, ihb h.2 h'.2⟩
  | and a b iha ihb => simp only [Cmd.starOk, Bool.and_eq_true] at h'; exact ⟨iha h.1 h'.1, ihb h.2 h'.2⟩
  | or a b iha ihb => simp only [Cmd.starOk, Bool.and_eq_true] at h'; exact ⟨iha h.1 h'.1, ihb h.2 h'.2⟩
  | cond c a b ihc iha ihb => simp only [Cmd.starOk, Bool.and_eq_true] at h'; exact ⟨ihc h.1 h'.1.1, iha h.2.1 h'.1.2, ihb h.2.2 h'.2⟩
  | each y l a iha => simp only [Cmd.starOk, Bool.and_eq_true, List.all_eq_true] at h'; exact ⟨h.1, fun w hw => ⟨h.2.1 w hw, h'.1 w hw⟩, iha h.2.2 h'.2⟩
theorem star_ok {w : Word} (h : Shell.noStar w = true) : Cmd.starOk.ok w = true := by
  have : w.dropWhile (fun p => Shell.noStar [p]) = [] := by
    induction w with
    | nil => rfl
    | cons p w ih => rw [show Shell.noStar (p :: w) = (Shell.noStar [p] && Shell.noStar w) by simp [Shell.noStar], Bool.and_eq_true] at h; rw [List.dropWhile_cons, if_pos h.1]; exact ih h.2
  unfold Cmd.starOk.ok; rw [this]; rfl
/-! ## The words of a pipeline and of a `for` as one row -/
def ins (c : Simple) : List In := .sign 21 :: (c.words.map .word ++ match c.file with | none => [] | some f => [.sign 11, .word f])
def outs (t : List Text × Option Text) : List Out := .sign 21 :: (t.1.map .text ++ match t.2 with | none => [] | some f => [.sign 11, .text f])
theorem fill_app (W : World) (l m : List In) : ∀ (σ : State) (o : List Out), fill W σ o (l ++ m) = (do let (o, σ) ← fill W σ o l; fill W σ o m) := by
  induction l with
  | nil => intro σ o; rfl
  | cons i l ih =>
    intro σ o; cases i with
    | sign b => rw [List.cons_append, fill, fill]; split; rfl; exact ih _ _
    | word w => rw [List.cons_append, fill, fill]; cases Shell.expand W σ (codeOs o).length w with | error e => rfl | ok a => exact ih _ _
theorem size_text (a : List Text) : (codeOs (a.map .text)).length = Shell.size a := by
  induction a with
  | nil => rfl
  | cons t a ih => rw [List.map_cons, show codeOs (.text t :: a.map .text) = (t ++ [15]) ++ codeOs (a.map .text) from rfl, List.length_append, ih]; simp [Shell.size]
theorem words_fill (W : World) (l : List Word) : ∀ (σ : State) (o : List Out), fill W σ o (l.map .word) = (do let (a, σ) ← Shell.words W σ (codeOs o).length l; .ok (o ++ a.map .text, σ)) := by
  induction l with
  | nil => intro σ o; simp [fill, Shell.words, bind, Except.bind]
  | cons w l ih =>
    intro σ o; rw [List.map_cons, fill, Shell.words]
    cases Shell.expand W σ (codeOs o).length w with
    | error e => rfl
    | ok a => obtain ⟨a, σ'⟩ := a; simp only [bind, Except.bind]; rw [ih, codeOs_app, List.length_append, size_text]
              cases Shell.words W σ' ((codeOs o).length + Shell.size a) l with
              | error e => rfl
              | ok b => simp [bind, Except.bind]
theorem allWords_fill (W : World) (l : List Simple) (hf : ∀ c ∈ l, ∀ f, c.file = some f → Shell.noStar f = true) : ∀ (σ : State) (o : List Out),
    fill W σ o (l.flatMap ins) = (do let (a, σ) ← Shell.allWords W σ (codeOs o).length l; .ok (o ++ a.flatMap outs, σ)) := by
  induction l with
  | nil => intro σ o; simp [fill, Shell.allWords, bind, Except.bind]
  | cons c l ih =>
    intro σ o; have ih := ih fun c h => hf c (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, ins, List.cons_append, fill, Shell.allWords]
    have o1 : (codeOs (o ++ [.sign 21])).length = (codeOs o).length + 1 := by rw [codeOs_app]; simp [codeOs, codeO]
    by_cases q : Shell.room < (codeOs o).length + 1
    · simp only [q, if_true]; rfl
    simp only [q, if_false]
    rw [List.append_assoc, fill_app, words_fill, o1]
    cases Shell.words W σ ((codeOs o).length + 1) c.words with
    | error e => rfl
    | ok a =>
      obtain ⟨a, σ'⟩ := a; simp only [bind, Except.bind]
      have o2 : (codeOs (o ++ [.sign 21] ++ a.map .text)).length = (codeOs o).length + 1 + Shell.size a := by rw [codeOs_app, List.length_append, o1, size_text]
      cases hc : c.file with
      | none => simp only [List.nil_append, Option.map_none, Option.any_none, Bool.false_eq_true, if_false, Option.getD_none, Nat.add_zero]
                rw [ih, o2]; cases Shell.allWords W σ' ((codeOs o).length + 1 + Shell.size a) l with
                | error e => rfl
                | ok b => simp [bind, Except.bind, pure, Except.pure, outs]
      | some f =>
        have o3 : (codeOs (o ++ [.sign 21] ++ a.map .text ++ [.sign 11])).length = (codeOs o).length + 1 + Shell.size a + 1 := by rw [codeOs_app, List.length_append, o2]; simp [codeOs, codeO]
        have o4 : (codeOs (o ++ [.sign 21] ++ a.map .text ++ [.sign 11] ++ [.text (Shell.flat σ' f)])).length = (codeOs o).length + 1 + Shell.size a + ((Shell.flat σ' f).length + 2) := by rw [codeOs_app, List.length_append, o3]; simp [codeOs, codeO]; omega
        simp only [List.cons_append, List.nil_append, Option.map_some, Option.any_some, decide_eq_true_eq, Option.getD_some]
        rw [fill, o2]
        by_cases q1 : Shell.room < (codeOs o).length + 1 + Shell.size a + 1
        · rw [if_pos q1, if_pos (by omega)]; rfl
        rw [if_neg q1, fill, Shell.expand, o3]; dsimp only
        by_cases q2 : Shell.room < (codeOs o).length + 1 + Shell.size a + (Shell.flat σ' f).length + 2
        · rw [if_pos (by omega), if_pos q2]; rfl
        rw [if_neg (by omega), if_neg q2, if_pos (hf c List.mem_cons_self f hc)]; simp only [bind, Except.bind, List.map_cons, List.map_nil]
        rw [ih, o4]; cases Shell.allWords W σ' ((codeOs o).length + 1 + Shell.size a + ((Shell.flat σ' f).length + 2)) l with
        | error e => rfl
        | ok b => simp [bind, Except.bind, pure, Except.pure, outs]
/-- the tools of a row, read back -/
def back1 : List (List Text × Option Text) × Bool → Out → List (List Text × Option Text) × Bool
  | (l, _), .sign b => if b = 21 then (([], none) :: l, false) else (l, true)
  | (t :: l, false), .text a => ((t.1 ++ [a], t.2) :: l, false)
  | (t :: l, true), .text a => ((t.1, some a) :: l, false)
  | ([], f), .text _ => ([], f)
def back (o : List Out) : List (List Text × Option Text) := (o.foldl back1 ([], false)).1.reverse
theorem back_words (a : List Text) : ∀ t l, (a.map .text).foldl back1 (t :: l, false) = ((t.1 ++ a, t.2) :: l, false) := by
  induction a with
  | nil => simp
  | cons b a ih => intro t l; rw [List.map_cons, List.foldl_cons, back1, ih]; simp
theorem back_eq (l : List (List Text × Option Text)) : back (l.flatMap outs) = l := by
  have : ∀ m, (l.flatMap outs).foldl back1 (m, false) = (l.reverse ++ m, false) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      intro m; obtain ⟨ws, f⟩ := t
      rw [List.flatMap_cons, List.foldl_append, outs, List.foldl_cons, List.foldl_append, back1]; simp only [if_true]; rw [back_words]
      cases f with
      | none => rw [List.foldl_nil, ih]; simp
      | some f => simp only [List.foldl_cons, List.foldl_nil, back1]; rw [if_neg (by decide)]; simp only [back1]; rw [ih]; simp
  rw [back, this]; simp
theorem size_all (l : List (List Text × Option Text)) : (codeOs (l.flatMap outs)).length = Shell.sizeAll l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨ws, f⟩ := t
    rw [List.flatMap_cons, codeOs_app, List.length_append, ih, outs, show codeOs (.sign 21 :: _) = [21] ++ codeOs _ from rfl, List.length_append, codeOs_app, List.length_append, size_text]
    cases f <;> simp [Shell.sizeAll, codeOs, codeO] <;> omega
def texts (o : List Out) : List Text := o.filterMap fun | .text t => some t | _ => none
theorem texts_eq (a : List Text) : texts (a.map .text) = a := by induction a with | nil => rfl | cons t a ih => simpa [texts] using ih
theorem allWords_length (W : World) (l : List Simple) : ∀ (σ : State) (n : Nat) (a σ'), Shell.allWords W σ n l = .ok (a, σ') → a.length = l.length := by
  induction l with
  | nil => intro σ n a σ' h; simp only [Shell.allWords] at h; cases h; rfl
  | cons c l ih =>
    intro σ n a σ' h; rw [Shell.allWords] at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    next z => cases h; simp only [List.length_cons]; rw [ih _ _ _ _ z]
/-! ## What is still to do -/
inductive K where
  | cmd (c : Cmd)
  | ifok (b : Cmd)      -- behind `&&`
  | ifnot (b : Cmd)     -- behind `||`
  | cond (a b : Cmd)
  | other (b : Cmd)     -- the `else`, behind what ran
  | close
  | again (at_ : Nat) (x : Text) (a : Cmd) (ws : List Text) (n : Nat)      -- the end of a `for`: where it begins, the words that are left, how much they hold
def codeK : K → Text
  | .cmd c => c.code
  | .ifok b => 24 :: (b.code ++ [27])
  | .ifnot b => 25 :: (b.code ++ [27])
  | .cond a b => 26 :: (a.code ++ 28 :: (b.code ++ [27]))
  | .other b => 28 :: (b.code ++ [27])
  | .close => [27]
  | .again .. => [20]
def codeKs (k : List K) : Text := k.flatMap codeK
def heldK : List K → Nat
  | [] => 0
  | .again _ _ _ _ n :: k => n + heldK k
  | _ :: k => heldK k
def le4 (n : Nat) : Text := [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8]
def codeW (ws : List Text) : Text := ws.flatMap (· ++ [15])
def stackK : List K → Text
  | [] => []
  | .again i _ _ ws n :: k => codeW ws ++ 14 :: (le4 i ++ le4 n) ++ stackK k
  | _ :: k => stackK k
def rounds (W : World) (x : Text) (a : Cmd) (ws : List Text) (σ : State) : End := ws.foldlM (fun s w => do let s ← Shell.set s x w (s.long + s.held); Shell.run W a s) σ
def runK (W : World) : List K → State → End
  | [], σ => .ok σ
  | .cmd c :: k, σ => do let σ ← Shell.run W c σ; runK W k σ
  | .ifok b :: k, σ => do let σ ← (if σ.status = 0 then Shell.run W b σ else .ok σ); runK W k σ
  | .ifnot b :: k, σ => do let σ ← (if σ.status = 0 then .ok σ else Shell.run W b σ); runK W k σ
  | .cond a b :: k, σ => do let σ ← (if σ.status = 0 then Shell.run W a σ else Shell.run W b σ); runK W k σ
  | .other _ :: k, σ => runK W k σ
  | .close :: k, σ => runK W k σ
  | .again _ x a ws _ :: k, σ => do let σ ← rounds W x a ws σ; runK W k { σ with held := heldK k }
/-- all that is known of it: names are names, words are words, and each open `for` stands where it says; `t`: where the tape begins, `e`: its end -/
def OkK (x : List UInt8) (t e : UInt64) : List K → Prop
  | [] => True
  | .cmd c :: k => Fit c ∧ OkK x t e k
  | .ifok b :: k => Fit b ∧ OkK x t e k
  | .ifnot b :: k => Fit b ∧ OkK x t e k
  | .cond a b :: k => Fit a ∧ Fit b ∧ OkK x t e k
  | .other b :: k => Fit b ∧ OkK x t e k
  | .close :: k => OkK x t e k
  | .again i y a ws n :: k => (Shell.isName y = true ∧ Fit a ∧ (∀ w ∈ ws, ∀ b ∈ w, big b) ∧ Shell.size ws + 9 ≤ n ∧
      ∃ (l : List Word) (j : UInt64), (∀ w ∈ l, OkW w ∧ Cmd.starOk.ok w = true) ∧ j.toNat = t.toNat + i ∧ Seg x j e (30 :: (y ++ 4 :: (l.flatMap Shell.wordCode ++ 31 :: (a.code ++ 20 :: codeKs k))))) ∧ OkK x t e k
/-- a command that does not begin with another one -/
def Head : K → Prop
  | .cmd (.then' ..) | .cmd (.and ..) | .cmd (.or ..) | .cmd (.cond ..) | .cmd .blank => False
  | _ => True
theorem bind_ok {A B C E} (r : Except E A) (f : A → Except E B) (g : B → Except E C) : ((r >>= f) >>= g) = r >>= fun a => f a >>= g := by cases r <;> rfl
/-- the same, with a sign in front, or nothing -/
theorem head_eq (x : List UInt8) (t e : UInt64) (c : Cmd) : ∀ k, OkK x t e (.cmd c :: k) → ∃ k', OkK x t e k' ∧ codeKs k' = codeKs (.cmd c :: k) ∧ heldK k' = heldK k ∧ stackK k' = stackK k ∧ (∀ W σ, runK W k' σ = runK W (.cmd c :: k) σ) ∧ (k' = k ∨ ∃ h r, k' = h :: r ∧ Head h) := by
  induction c with
  | pipe l => exact fun k h => ⟨_, h, rfl, rfl, rfl, fun _ _ => rfl, .inr ⟨_, _, rfl, trivial⟩⟩
  | set y w => exact fun k h => ⟨_, h, rfl, rfl, rfl, fun _ _ => rfl, .inr ⟨_, _, rfl, trivial⟩⟩
  | each y l a => exact fun k h => ⟨_, h, rfl, rfl, rfl, fun _ _ => rfl, .inr ⟨_, _, rfl, trivial⟩⟩
  | nothing => exact fun k h => ⟨_, h, rfl, rfl, rfl, fun _ _ => rfl, .inr ⟨_, _, rfl, trivial⟩⟩
  | blank => exact fun k h => ⟨k, h.2, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl⟩
  | then' a b iha ihb =>
    intro k h
    obtain ⟨k1, h1, h2, h3, h4, h5, h6⟩ := iha (.cmd b :: k) ⟨h.1.1, h.1.2, h.2⟩
    have code : codeKs (.cmd a :: .cmd b :: k) = codeKs (.cmd (.then' a b) :: k) := by simp [codeKs, codeK, Cmd.code]
    have runs : ∀ W σ, runK W (.cmd a :: .cmd b :: k) σ = runK W (.cmd (.then' a b) :: k) σ := fun W σ => by simp only [runK, Shell.run, bind_ok]
    rcases h6 with rfl | h6
    · obtain ⟨k2, g1, g2, g3, g4, g5, g6⟩ := ihb k ⟨h.1.2, h.2⟩
      exact ⟨k2, g1, by rw [g2, h2, code], g3, g4, fun W σ => by rw [g5, h5, runs], g6⟩
    · exact ⟨k1, h1, by rw [h2, code], h3, h4, fun W σ => by rw [h5, runs], .inr h6⟩
  | and a b iha _ =>
    intro k h
    obtain ⟨k1, h1, h2, h3, h4, h5, h6⟩ := iha (.ifok b :: k) ⟨h.1.1, h.1.2, h.2⟩
    exact ⟨k1, h1, by rw [h2]; simp [codeKs, codeK, Cmd.code], h3, h4, fun W σ => by rw [h5]; simp only [runK, Shell.run, bind_ok], .inr (by rcases h6 with rfl | h6; exact ⟨_, _, rfl, trivial⟩; exact h6)⟩
  | or a b iha _ =>
    intro k h
    obtain ⟨k1, h1, h2, h3, h4, h5, h6⟩ := iha (.ifnot b :: k) ⟨h.1.1, h.1.2, h.2⟩
    exact ⟨k1, h1, by rw [h2]; simp [codeKs, codeK, Cmd.code], h3, h4, fun W σ => by rw [h5]; simp only [runK, Shell.run, bind_ok], .inr (by rcases h6 with rfl | h6; exact ⟨_, _, rfl, trivial⟩; exact h6)⟩
  | cond c a b ihc _ _ =>
    intro k h
    obtain ⟨k1, h1, h2, h3, h4, h5, h6⟩ := ihc (.cond a b :: k) ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
    exact ⟨k1, h1, by rw [h2]; simp [codeKs, codeK, Cmd.code], h3, h4, fun W σ => by rw [h5]; simp only [runK, Shell.run, bind_ok], .inr (by rcases h6 with rfl | h6; exact ⟨_, _, rfl, trivial⟩; exact h6)⟩
/-- nothing is left, or a sign stands in front -/
theorem heads (x : List UInt8) (t e : UInt64) (k : List K) : OkK x t e k → ∃ k', OkK x t e k' ∧ codeKs k' = codeKs k ∧ heldK k' = heldK k ∧ stackK k' = stackK k ∧ (∀ W σ, runK W k' σ = runK W k σ) ∧ (k' = [] ∨ ∃ h r, k' = h :: r ∧ Head h) := by
  induction k with
  | nil => exact fun h => ⟨[], h, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl⟩
  | cons i k ih =>
    intro h
    cases i with
    | cmd c =>
      obtain ⟨k1, h1, h2, h3, h4, h5, h6⟩ := head_eq x t e c k h
      rcases h6 with rfl | h6
      · obtain ⟨k2, g1, g2, g3, g4, g5, g6⟩ := ih h.2
        exact ⟨k2, g1, by rw [g2, h2], g3, g4, fun W σ => by rw [g5, h5], g6⟩
      · exact ⟨k1, h1, h2, h3, h4, h5, .inr h6⟩
    | _ => exact ⟨_, h, rfl, rfl, rfl, fun _ _ => rfl, .inr ⟨_, _, rfl, trivial⟩⟩
end Script
