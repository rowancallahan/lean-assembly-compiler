-- uses: Cuts Opts NumOpt Print Say Files Same
/-! ## What a difference is -/
/-- a step of a way from one text to another: a line stays, or some lines are taken away and others are put in their place -/
inductive Step where
  | keep (l m : Line)
  | swap (gone come : List Line)
def old : List Step → List Line
  | [] => []
  | .keep l _ :: s => l :: old s
  | .swap d _ :: s => d ++ old s
def new : List Step → List Line
  | [] => []
  | .keep _ m :: s => m :: new s
  | .swap _ a :: s => a ++ new s
/-- how many lines are taken away or put in -/
def changes : List Step → Nat
  | [] => 0
  | .keep _ _ :: s => changes s
  | .swap d a :: s => d.length + a.length + changes s
def Step.stays : Step → Bool
  | .keep _ _ => true
  | .swap _ _ => false
/-- there is a line that stays between two changes, and no change is empty -/
def tidy : List Step → Prop
  | [] => True
  | .keep _ _ :: s => tidy s
  | .swap d a :: s => (d ≠ [] ∨ a ≠ []) ∧ (s = [] ∨ ∃ l m t, s = .keep l m :: t) ∧ tidy s
def isSpace (c : UInt8) : Bool := c == 32 || 9 ≤ c && c ≤ 13
def isBlank (c : UInt8) : Bool := c == 32 || c == 9
theorem dropWhile_le {A : Type} (p : A → Bool) (l : List A) : (l.dropWhile p).length ≤ l.length := by
  induction l with | nil => exact Nat.le_refl _ | cons a l ih => rw [List.dropWhile_cons]; split; simp; omega; exact Nat.le_refl _
/-- every run of blanks as one space -/
def collapse : Line → Line
  | [] => []
  | c :: l => if isBlank c then 32 :: collapse (l.dropWhile isBlank) else c :: collapse l
termination_by l => l.length
decreasing_by
  · have := dropWhile_le isBlank l; simp; omega
  · simp
/-- what is compared: the line; with -b without the white space at its end and with every run of blanks as one space -/
def key (b : Bool) (l : Line) : Line := if b then collapse (l.reverse.dropWhile isSpace).reverse else l
/-- the two lines of every step that stays are equal under `K` -/
def Level (K : Line → Line) : List Step → Prop
  | [] => True
  | .keep l m :: s => K l = K m ∧ Level K s
  | .swap _ _ :: s => Level K s
/-- `s` leads from the text `f` to the text `g`, lines that stay are equal (`b`: as -b sees them), and no such way is shorter, if there is one with at most 2000 changes -/
structure Way (b : Bool) (f g : List UInt8) (s : List Step) : Prop where
  from' : old s = cuts f
  to' : new s = cuts g
  level : Level (key b) s
  clean : tidy s
  short : ∀ s', old s' = cuts f → new s' = cuts g → Level (key b) s' → changes s ≤ changes s' ∨ 2000 < changes s'
/-! ### How it is written -/
def noNewline : List UInt8 := text "\n\\ No newline at end of file\n"
def shown (front : List UInt8) (l : Line) : List UInt8 := front ++ l ++ if l.getLast? = some 10 then [] else noNewline
/-- the `n` lines behind the first `i` ones; the numbers start with 1 -/
def lineRange (i n : Nat) : List UInt8 := if n ≤ 1 then digits (i + n) else digits (i + 1) ++ [44] ++ digits (i + n)
/-- The normal form. 97 is `a`, 99 `c`, 100 `d`; `i` and `j` lines have been passed -/
def normalForm : Nat → Nat → List Step → List UInt8
  | _, _, [] => []
  | i, j, .keep _ _ :: s => normalForm (i + 1) (j + 1) s
  | i, j, .swap d a :: s => lineRange i d.length ++ [if d = [] then 97 else if a = [] then 100 else 99] ++ lineRange j a.length ++ [10] ++ d.flatMap (shown (text "< ")) ++
      (if d = [] ∨ a = [] then [] else text "---\n") ++ a.flatMap (shown (text "> ")) ++ normalForm (i + d.length) (j + a.length) s
/-- A unified piece begins with a change; here it is cut off from the rest. It goes on over lines that stay, if there are at most 2 · `c` of them before the next change, and ends with up to `c` of them -/
def pieceOf (c : Nat) : List Step → List Step × List Step
  | .swap d a :: s =>
    let run := s.takeWhile Step.stays
    let later := s.dropWhile Step.stays
    if later.isEmpty ∨ 2 * c < run.length then (.swap d a :: s.take (min c run.length), s.drop (min c run.length)) else
    let p := pieceOf c later
    (.swap d a :: run ++ p.1, p.2)
  | s => ([], s)
termination_by s => s.length
decreasing_by have := dropWhile_le Step.stays s; simp; omega
def unifiedRange (i n : Nat) : List UInt8 := if n = 1 then digits (i + 1) else digits (if n = 0 then i else i + 1) ++ [44] ++ digits n
def Step.written : Step → List UInt8
  | .keep l _ => shown [32] l
  | .swap d a => d.flatMap (shown [45]) ++ a.flatMap (shown [43])
/-- The unified form with `c` lines around the changes; `n` is at least the number of steps -/
def unifiedForm (c : Nat) : Nat → Nat → Nat → List Step → List UInt8
  | 0, _, _, _ => []
  | n + 1, i, j, s =>
    let run := s.takeWhile Step.stays
    let later := s.dropWhile Step.stays
    if later.isEmpty then [] else
    let skip := run.length - c
    let p := run.drop skip ++ (pieceOf c later).1
    text "@@ -" ++ unifiedRange (i + skip) (old p).length ++ text " +" ++ unifiedRange (j + skip) (new p).length ++ text " @@\n" ++ p.flatMap Step.written ++
      unifiedForm c n (i + skip + (old p).length) (j + skip + (new p).length) (pieceOf c later).2
/-! ### The context form -/
def Step.takes : Step → Bool
  | .keep _ _ => false
  | .swap d _ => !d.isEmpty
def Step.puts : Step → Bool
  | .keep _ _ => false
  | .swap _ a => !a.isEmpty
/-- a step as the first file shows it: 33 `!` for a change with lines on both sides, else `- ` -/
def Step.left : Step → List UInt8
  | .keep l _ => shown (text "  ") l
  | .swap d a => d.flatMap (shown (if a = [] then text "- " else text "! "))
def Step.right : Step → List UInt8
  | .keep _ m => shown (text "  ") m
  | .swap d a => a.flatMap (shown (if d = [] then text "+ " else text "! "))
/-- The context form with `c` lines around the changes; the pieces are those of the unified form. The lines of a file are left out if none of them changes -/
def contextForm (c : Nat) : Nat → Nat → Nat → List Step → List UInt8
  | 0, _, _, _ => []
  | n + 1, i, j, s =>
    let run := s.takeWhile Step.stays
    let later := s.dropWhile Step.stays
    if later.isEmpty then [] else
    let skip := run.length - c
    let p := run.drop skip ++ (pieceOf c later).1
    text "***************\n*** " ++ lineRange (i + skip) (old p).length ++ text " ****\n" ++ (if p.any Step.takes then p.flatMap Step.left else []) ++
      text "--- " ++ lineRange (j + skip) (new p).length ++ text " ----\n" ++ (if p.any Step.puts then p.flatMap Step.right else []) ++
      contextForm c n (i + skip + (old p).length) (j + skip + (new p).length) (pieceOf c later).2
/-! ### The two forms for `ed`: 97 `a`, 99 `c`, 100 `d` -/
def letterOf (d a : List Line) : UInt8 := if d = [] then 97 else if a = [] then 100 else 99
/-- a line of a text: with a newline -/
def whole (l : Line) : Line := if l.getLast? = some 10 then l else l ++ [10]
/-- the text of `a` or `c` for `ed`, which a lone `.` would end: it goes in as `..`, then `s/.//` takes one `.` away and `a` goes on -/
def edText : List Line → List UInt8
  | [] => text ".\n"
  | l :: ls => if l = [46] ∨ l = [46, 10] then text "..\n.\ns/.//\n" ++ (if ls = [] then [] else text "a\n" ++ edText ls) else whole l ++ edText ls
/-- -e: the changes, the last one first, so that the numbers of the lines before it stay right; `i` lines of the first file have been passed -/
def edForm : Nat → List Step → List UInt8
  | _, [] => []
  | i, .keep _ _ :: s => edForm (i + 1) s
  | i, .swap d a :: s => edForm (i + d.length) s ++ (lineRange i d.length ++ [letterOf d a] ++ [10] ++ (if a = [] then [] else edText a))
def spacedRange (i n : Nat) : List UInt8 := if n ≤ 1 then digits (i + n) else digits (i + 1) ++ [32] ++ digits (i + n)
/-- -f: the letter first, then the lines of the first file, in the order of the file -/
def forwardForm : Nat → List Step → List UInt8
  | _, [] => []
  | i, .keep _ _ :: s => forwardForm (i + 1) s
  | i, .swap d a :: s => [letterOf d a] ++ spacedRange i d.length ++ [10] ++ (if a = [] then [] else a.flatMap whole ++ text ".\n") ++ forwardForm (i + d.length) s
/-! ### The program. The options: 67 `C`, 85 `U`, 97 `a`, 98 `b`, 99 `c`, 100 `d`, 101 `e`, 102 `f`, 113 `q`, 117 `u` -/
inductive Form where
  | quiet
  | normal
  | unified (c : Nat)
  | context (c : Nat)
  | ed
  | forward
/-- the form and the two names; `-a` and `-d` change nothing -/
def asked (args : List (List UInt8)) : Option (Form × Bool × List UInt8 × List UInt8) := match options [97, 100, 113, 117, 101, 102, 99, 98] [85, 67] [] args with
  | some (l, [p, q]) =>
    let uni := has 85 l || has 117 l
    let con := has 67 l || has 99 l
    match numberOr 3 (valueOf 85 l), numberOr 3 (valueOf 67 l) with
    | some u, some c => if has 101 l && has 102 l || (has 101 l || has 102 l) && (uni || con) || uni && con then none else
      some (if has 113 l then .quiet else if has 101 l then .ed else if has 102 l then .forward else if con then .context c else if uni then .unified u else .normal, has 98 l, p, q)
    | _, _ => none
  | _ => none
/-- what is printed for a way `s` -/
def Form.shows (p q : List UInt8) (s : List Step) : Form → List UInt8
  | .quiet => text "Files " ++ p ++ text " and " ++ q ++ text " differ\n"
  | .normal => normalForm 0 0 s
  | .ed => edForm 0 s
  | .forward => forwardForm 0 s
  | .context c => text "*** " ++ p ++ text "\n--- " ++ q ++ [10] ++ contextForm c (s.length + 1) 0 0 s
  | .unified c => text "--- " ++ p ++ text "\n+++ " ++ q ++ [10] ++ unifiedForm c (s.length + 1) 0 0 s
/-- **What `diff` has to do**: status 2 for wrong arguments, 0 and no output for files whose lines are all equal (`key`), else 1, and the output is a shortest way from the first file to the second -/
def Does (args : List (List UInt8)) (f g : List UInt8) (out : List UInt8) (status : UInt8) : Prop := match asked args with
  | none => out = [] ∧ status = 2
  | some (form, b, p, q) => if (cuts f).map (key b) = (cuts g).map (key b) then out = [] ∧ status = 0 else status = 1 ∧ ∃ s, Way b f g s ∧ out = form.shows p q s
