-- uses: AwkTree
/-! ## awk: how the text of a program and of a pattern is read
No meaning here: `program` makes a list of rules from a text, `awkPattern` a pattern. -/
/-! ### Words
A program is read into words first. `op`: a sign, a word of the language or a newline ("\n"); `fn`: the name of a function. -/
inductive Word where
  | num (n : Int)
  | str (s : Bytes)
  | ere (s : Bytes)
  | name (s : Bytes)
  | fn (s : String)
  | op (s : String)
deriving DecidableEq
def Word.isOp (s : String) : Word → Bool
  | .op t => s == t
  | _ => false
def isLetter (c : UInt8) : Bool := 65 ≤ c && c ≤ 90 || 97 ≤ c && c ≤ 122 || c == 95
def nameChar (c : UInt8) : Bool := isLetter c || isDigit c
def isOctal (c : UInt8) : Bool := 48 ≤ c && c ≤ 55
/-- `\ddd`, at most three digits -/
def octal (l : Bytes) : Option (UInt8 × Bytes) :=
  let d := (l.take 3).takeWhile isOctal; let n : Nat := d.foldl (fun n c => n * 8 + (c.toNat - 48)) 0
  if d = [] ∨ n = 0 ∨ 255 < n then none else some (n.toUInt8, l.drop d.length)
/-- the byte that `\c` stands for in a text -/
def slash (c : UInt8) : Option UInt8 :=
  if c = 110 then some 10 else if c = 116 then some 9 else if c = 114 then some 13 else if c = 97 then some 7 else if c = 98 then some 8 else if c = 102 then some 12 else if c = 118 then some 11 else
  if c = 92 ∨ c = 34 ∨ c = 47 then some c else none
/-- What `"..."` stands for: the text behind the first quote, up to the next one. `quote` is false for the value of -v and -F, which ends with the text. Another letter behind a backslash is refused: the real ones differ -/
def quoted (quote : Bool) : Nat → Bytes → Option (Bytes × Bytes)
  | 0, _ => none
  | _, [] => if quote then none else some ([], [])
  | n + 1, c :: l =>
    if quote && c == 34 then some ([], l) else
    if quote && c == 10 then none else
    if c = 92 then (match octal l with
      | some (b, l) => (quoted quote n l).map fun r => (b :: r.1, r.2)
      | none => match l with
        | [] => none
        | d :: l => match slash d with
          | none => none
          | some b => (quoted quote n l).map fun r => (b :: r.1, r.2)) else
    (quoted quote n l).map fun r => (c :: r.1, r.2)
/-! ### Patterns
awk's own rules for a backslash; the result is a text for the reader of `sed -E` -/
/-- a byte as itself -/
def plain (c : UInt8) : Bytes := if (txt ".[]()*+?{}|^$\\").contains c then [92, c] else [c]
/-- how the reader of `sed` wants a newline and a backslash in `[ ]` -/
def inSed (c : UInt8) : Bytes := if c = 10 then txt "\\n" else if c = 92 then txt "\\\\" else [c]
/-- The inside of `[ ]`: a backslash quotes there too. `sp`: which of `] ^ -` came with a backslash; they are put where they stand for themselves. `at'`: 0 nothing has been read, 1 the last sign was a plain `-`, 2 else. Refused: such a sign as an end of a range -/
def inSet : Nat → Nat → List UInt8 → Bytes → Option (List UInt8 × Bytes × Bytes)
  | 0, _, _, _ => none
  | _, _, _, [] => none
  | n + 1, at', sp, c :: l =>
    let add := fun (b : Bytes) (k : Nat) (l : Bytes) => (inSet n k sp l).map fun (sp, s, r) => (sp, b ++ s, r)
    let one := fun (b : UInt8) (l : Bytes) =>
      if b = 93 ∨ b = 94 ∨ b = 45 then (if at' = 1 ∨ l.head? = some 45 then none else inSet n 2 (b :: sp) l) else
      if b = 91 ∧ (l.head? = some 58 ∨ l.head? = some 46 ∨ l.head? = some 61) then none else add (inSed b) 2 l
    if c = 92 then (match octal l with
      | some (b, l) => one b l
      | none => match l with
        | [] => none
        | d :: l => if (txt ".[]()*+?{}|^$-").contains d then one d l else (slash d).bind fun b => one b l) else
    if c = 91 ∧ (l.head? = some 58 ∨ l.head? = some 46 ∨ l.head? = some 61) then (match l with
      | d :: l => let a := l.takeWhile (· ≠ 93); add ([91, d] ++ a ++ [93]) 2 (l.drop (a.length + 1))  -- up to the `]` of `:]`
      | [] => none) else
    if c = 93 ∧ at' ≠ 0 then some (sp, [], l) else add [c] (if c = 45 ∧ at' ≠ 0 then 1 else 2) l
/-- a set with the quoted signs in it: `]` first, then the rest, `^` and `-` last -/
def setText (no : Bool) (sp : List UInt8) (s : Bytes) : Bytes :=
  let has := fun (b : UInt8) => if sp.contains b then [b] else []
  let s := has 93 ++ s
  if !no ∧ s = [] then (if sp.contains 45 then (if sp.contains 94 then txt "[-^]" else txt "-") else txt "\\^") else
  txt (if no then "[^" else "[") ++ s ++ has 94 ++ has 45 ++ [93]
def ereText : Nat → Bytes → Option Bytes
  | 0, _ => none
  | _, [] => some []
  | n + 1, c :: l =>
    if c = 92 then (match octal l with
      | some (b, l) => (ereText n l).map (plain b ++ ·)
      | none => match l with
        | [] => none
        | d :: l => if (txt ".[]()*+?{}|^$\\").contains d then (ereText n l).map ([92, d] ++ ·) else (slash d).bind fun b => (ereText n l).map (plain b ++ ·)) else
    if c = 91 then
      let no : Bool := l.head? = some 94
      (inSet (l.length + 1) 0 [] (if no then l.tail else l)).bind fun (sp, s, r) => (ereText n r).map (setText no sp s ++ ·)
    else (ereText n l).map (c :: ·)
/-- A 0 byte is refused, and what takes more room than `grep` and `sed` allow -/
def awkPattern (l : Bytes) : Option Pat := if 0 ∈ l then none else ((ereText (l.length + 1) l).bind fun l => patternOf .extended false l true).filter fun p => room p ≤ 65536

/-- the text of a pattern up to the next `/` that is not behind a backslash -/
def slashed' : Bytes → Option (Bytes × Bytes)
  | 92 :: d :: l => if d = 10 then none else (slashed' l).map fun r => (92 :: d :: r.1, r.2)
  | c :: l => if c = 47 then some ([], l) else if c = 10 then none else (slashed' l).map fun r => (c :: r.1, r.2)
  | [] => none
def functions : List String := ["length", "substr", "index", "split", "sub", "gsub", "match", "tolower", "toupper", "sprintf", "int"]
def keywords : List String := ["BEGIN", "END", "if", "else", "while", "do", "for", "in", "break", "continue", "next", "exit", "delete", "print", "printf"]
/-- names that mean something in awk, or in one of the real ones, and that this one does not have -/
def missing : List String := ["function", "func", "getline", "nextfile", "system", "close", "fflush", "rand", "srand", "sin", "cos", "atan2", "exp", "log", "sqrt", "return", "ENVIRON", "ARGC", "ARGV", "RS", "RT", "FPAT", "FIELDWIDTHS", "IGNORECASE", "BINMODE", "LINT", "TEXTDOMAIN", "PROCINFO", "SYMTAB", "FUNCTAB", "ERRNO", "ARGIND", "switch", "case", "default",
  "and", "or", "xor", "compl", "lshift", "rshift", "gensub", "asort", "asorti", "strftime", "systime", "mktime", "strtonum", "patsplit", "typeof", "isarray", "dcgettext", "dcngettext", "bindtextdomain", "include", "load", "namespace"]
/-- longer ones first -/
def signs : List String := ["**=", "&&", "||", "++", "--", "+=", "-=", "*=", "/=", "%=", "^=", "==", "<=", ">=", "!=", "!~", ">>", "**", "{", "}", "(", ")", "[", "]", ";", ",", "+", "-", "*", "/", "%", "^", "!", "<", ">", "|", "?", ":", "~", "$", "="]
/-- behind these a `/` divides; elsewhere it begins a pattern -/
def endsValue : Word → Bool
  | .num _ | .str _ | .name _ => true
  | .fn s => s == "length"
  | .op s => s == ")" || s == "]" || s == "$" || s == "++" || s == "--"
  | .ere _ => false
def wordsOf : Nat → Option Word → Bytes → Option (List Word)
  | 0, _, _ => none
  | _, _, [] => some []
  | n + 1, before, c :: l =>
    let go := fun (w : Word) (r : Bytes) => (wordsOf n (some w) r).map (w :: ·)
    if c = 32 ∨ c = 9 then wordsOf n before l else
    if c = 10 then go (.op "\n") l else
    if c = 35 then wordsOf n before (l.dropWhile (· ≠ 10)) else
    if c = 92 then (match l with | 10 :: l => wordsOf n before l | _ => none) else
    if c = 34 then (match quoted true maxSteps l with | none => none | some (s, r) => go (.str s) r) else
    if isLetter c then
      let w := (c :: l).takeWhile nameChar; let r := (c :: l).dropWhile nameChar
      match functions.find? (txt · = w) with
      | some f => go (.fn f) r
      | none => match keywords.find? (txt · = w) with
        | some k => go (.op k) r
        | none => if missing.any (txt · = w) ∨ r.head? = some 40 then none else go (.name w) r
    else match unsigned (c :: l) with
      | some (m, e, r) => if c = 48 ∧ (l.head? = some 120 ∨ l.head? = some 88) then none else match (Decimal.mk false m e).whole with
        | some (k, true) => go (.num k) r
        | _ => none
      | none =>
        if c = 47 ∧ (before.map endsValue).getD false = false then (match slashed' l with | none => none | some (s, r) => if (awkPattern s).isNone then none else go (.ere s) r) else
        match signs.find? (fun s => (txt s).isPrefixOf (c :: l)) with
        | some s => if s = "**" ∨ s = "**=" ∨ s = ">>" then none else go (.op s) (l.drop ((txt s).length - 1))
        | none => none

/-! ### Reading expressions
Levels, the loosest first: 0 `?:`, 1 `||`, 2 `&&`, 3 `in`, 4 `~ !~`, 5 comparisons, 6 two values side by side, 7 `+ -`, 8 `* / %`, 9 `- + !` in front, 10 `^`, 11 `++ --` and `=`, 12 the rest.
`gt`: a `>` compares (not so in `print a > b`). `eq`: an assignment may begin here: `a && b = 1` is `a && (b = 1)`, but `a + b = 1` is wrong. -/
abbrev Part (α : Type) := Option (α × List Word)
def isLeft : Expr → Bool
  | .name _ | .index _ _ | .field _ => true
  | _ => false
def newlines : List Word → List Word
  | .op "\n" :: l => newlines l
  | l => l
def assignOp : String → Option (Option Op)
  | "=" => some none
  | "+=" => some (some .add)
  | "-=" => some (some .sub)
  | "*=" => some (some .mul)
  | "/=" => some (some .div)
  | "%=" => some (some .mod)
  | "^=" => some (some .pow)
  | _ => none
def cmpOp (gt : Bool) : String → Option Cmp
  | "<" => some .lt
  | "<=" => some .le
  | "==" => some .eq
  | "!=" => some .ne
  | ">=" => some .ge
  | ">" => if gt then some .gt else none
  | _ => none
/-- can a value begin here, side by side with one before it? Not with a sign: `a -1` is a difference -/
def begins : List Word → Bool
  | .num _ :: _ | .str _ :: _ | .name _ :: _ | .fn _ :: _ => true
  | .op s :: _ => s == "$" || s == "(" || s == "++" || s == "--"
  | _ => false
/-- how many arguments a function takes -/
def arity (f : String) (n : Nat) : Bool := match f with
  | "length" => n ≤ 1
  | "substr" | "split" | "sub" | "gsub" => n = 2 || n = 3
  | "index" | "match" => n = 2
  | "sprintf" => 1 ≤ n
  | _ => n = 1
/-- `++` or `--` -/
def stepSign : List Word → Option (Int × List Word)
  | .op s :: l => if s = "++" then some (1, l) else if s = "--" then some (-1, l) else none
  | _ => none
mutual
def exprAt : Nat → Bool → Bool → Nat → List Word → Part Expr
  | 0, _, _, _, _ => none
  | n + 1, gt, eq, lv, l => match lv with
    | 0 => match exprAt n gt true 1 l with
      | some (c, .op "?" :: l) => match exprAt n gt true 0 l with
        | some (a, .op ":" :: l) => (exprAt n gt true 0 l).map fun (b, l) => (.cond c a b, l)
        | _ => none
      | r => r
    | 5 => match exprAt n gt true 6 l with
      | some (a, .op s :: l) => match cmpOp gt s with
        | some o => (exprAt n gt true 6 l).map fun (b, l) => (.cmp o a b, l)
        | none => some (a, .op s :: l)
      | r => r
    | 9 => match l with
      | .op "-" :: l => (exprAt n gt false 9 l).map fun (a, l) => (.neg a, l)
      | .op "+" :: l => (exprAt n gt false 9 l).map fun (a, l) => (.pos a, l)
      | .op "!" :: l => (exprAt n gt false 9 l).map fun (a, l) => (.not a, l)
      | l => exprAt n gt eq 10 l
    | 10 => match exprAt n gt eq 11 l with
      | some (a, .op "^" :: l) => (exprAt n gt false 9 l).map fun (b, l) => (.calc' .pow a b, l)
      | r => r
    | 11 => match stepSign l with
      | some (d, l) => (exprAt n gt false 12 l).bind fun (x, l) => if isLeft x then some (.incr true d x, l) else none
      | none => match exprAt n gt false 12 l with
        | some (x, .op s :: l) => if !isLeft x then some (x, .op s :: l) else
          if s = "++" then some (.incr false 1 x, l) else if s = "--" then some (.incr false (-1) x, l) else match (if eq then assignOp s else none) with
          | some o => (exprAt n gt true 0 l).map fun (e, l) => (.assign o x e, l)
          | none => some (x, .op s :: l)
        | r => r
    | 12 => match l with
      | .num k :: l => some (.num k, l)
      | .str s :: l => some (.str s, l)
      | .ere s :: l => (awkPattern s).map fun p => (.ere p, l)
      | .name a :: .op "[" :: l => match argsAt n true l with
        | some (i, .op "]" :: l) => some (.index a i, l)
        | _ => none
      | .name a :: l => some (.name a, l)
      | .op "$" :: l => (match l with
        | .op s :: _ => if s = "-" ∨ s = "+" ∨ s = "!" then exprAt n gt false 9 l else if s = "++" ∨ s = "--" then exprAt n gt false 11 l else exprAt n gt false 12 l
        | _ => exprAt n gt false 12 l).map fun (e, l) => (.field e, l)
      | .op "(" :: l => match argsAt n true l with
        | some ([e], .op ")" :: l) => some (if isLeft e then .paren e else e, l)
        | some (i, .op ")" :: .op "in" :: .name a :: l) => some (.isIn i a, l)
        | _ => none
      | .fn f :: .op "(" :: l => if f = "length" ∧ l.head? = some (.op ")") then some (.call "length" [], l.tail) else match argsAt n true l with
        | some (es, .op ")" :: l) => if arity f es.length then some (.call f es, l) else none
        | _ => none
      | .fn f :: l => if f = "length" then some (.call "length" [], l) else none
      | _ => none
    -- 1, 2, 3, 4, 6, 7, 8: a row, from the left
    | lv => (exprAt n gt (eq || lv < 5) (lv + 1) l).bind fun (a, l) => moreOf n gt lv a l
/-- the values behind `a` on the same level -/
def moreOf : Nat → Bool → Nat → Expr → List Word → Part Expr
  | 0, _, _, _, _ => none
  | n + 1, gt, lv, a, l =>
    let two := fun (f : Expr → Expr) (l : List Word) => (exprAt n gt (lv < 5) (lv + 1) l).bind fun (b, l) => moreOf n gt lv (f b) l
    match lv, l with
    | 1, .op "||" :: l => two (.or a) (newlines l)
    | 2, .op "&&" :: l => two (.and a) (newlines l)
    | 3, .op "in" :: .name x :: l => moreOf n gt lv (.isIn [a] x) l
    | 4, .op "~" :: l => (exprAt n gt true 5 l).map fun (b, l) => (.fits false a b, l)
    | 4, .op "!~" :: l => (exprAt n gt true 5 l).map fun (b, l) => (.fits true a b, l)
    | 6, l => if begins l then two (.cat a) l else some (a, l)
    | 7, .op "+" :: l => two (.calc' .add a) l
    | 7, .op "-" :: l => two (.calc' .sub a) l
    | 8, .op "*" :: l => two (.calc' .mul a) l
    | 8, .op "/" :: l => two (.calc' .div a) l
    | 8, .op "%" :: l => two (.calc' .mod a) l
    | _, l => some (a, l)
/-- one or more, with commas -/
def argsAt : Nat → Bool → List Word → Part (List Expr)
  | 0, _, _ => none
  | n + 1, gt, l => match exprAt n gt true 0 l with
    | some (e, .op "," :: l) => (argsAt n gt (newlines l)).map fun (es, l) => (e :: es, l)
    | some (e, l) => some ([e], l)
    | none => none
end

/-! ### Reading statements -/
/-- behind a statement: a `;`, a newline, or the `}` that comes next -/
def endStmt : List Word → Option (List Word)
  | .op ";" :: l => some l
  | .op "\n" :: l => some l
  | .op "}" :: l => some (.op "}" :: l)
  | _ => none
/-- the word `s` stands here: what is behind it -/
def after' (s : String) (l : List Word) : Option (List Word) := if l.head? = some (.op s) then some l.tail else none
/-- behind the piece the word `s` must stand -/
def thenWord (s : String) (p : Part α) : Part α := p.bind fun (x, l) => (after' s l).map (x, ·)
def ended' (s : Stmt) (l : List Word) : Part Stmt := (endStmt l).map (s, ·)
/-- `print a, b` or `print (a, b)`. `print a > b` would write to a file: refused, for the `>` is left over -/
def printArgs (n : Nat) (l : List Word) : Part (List Expr) :=
  if (endStmt l).isSome then some ([], l) else
  match (after' "(" l).bind fun l => thenWord ")" (argsAt n true l) with
  | some (es, r) => if es.length = 1 ∨ r.head? = some (.op "in") then argsAt n false l else some (es, r)
  | none => argsAt n false l
/-- a statement that may stand in the head of a `for` -/
def simpleAt (n : Nat) : List Word → Part Stmt
  | .op "print" :: l => (printArgs n l).map fun (es, l) => (.print es, l)
  | .op "printf" :: l => (printArgs n l).bind fun (es, l) => if es.isEmpty then none else some (.printf es, l)
  | .op "delete" :: .name a :: .op "[" :: l => match argsAt n true l with
    | some (i, .op "]" :: l) => some (.delete a (some i), l)
    | _ => none
  | .op "delete" :: .name a :: l => some (.delete a none, l)
  | l => (exprAt n true true 0 l).map fun (e, l) => (.expr e, l)
/-- `( e )` -/
def inParens (n : Nat) (l : List Word) : Part Expr := (after' "(" l).bind fun l => thenWord ")" (exprAt n true true 0 l)
/-- the three parts in the head of a `for` -/
def firstOf (n : Nat) (l : List Word) : Part Stmt := match after' ";" l with
  | some l => some (.block [], l)
  | none => thenWord ";" (simpleAt n l)
def testOf (n : Nat) (l : List Word) : Part Expr := match after' ";" l with
  | some l => some (.num 1, l)
  | none => thenWord ";" (exprAt n true true 0 l)
def stepOf (n : Nat) (l : List Word) : Part Stmt := match after' ")" l with
  | some l => some (.block [], l)
  | none => thenWord ")" (simpleAt n l)
/-- behind newlines and one `;` -/
def overEnd (l : List Word) : List Word := match after' ";" (newlines l) with
  | some l => newlines l
  | none => newlines l
mutual
/-- `inLoop`: `break` and `continue` have a loop around them; `main`: `next` is allowed -/
def stmtAt (main : Bool) : Nat → Bool → List Word → Part Stmt
  | 0, _, _ => none
  | n + 1, inLoop, l =>
    match l with
    | .op "{" :: l => (blockAt main n inLoop l).map fun (ss, l) => (.block ss, l)
    | .op ";" :: l => some (.block [], l)
    | .op "if" :: l => (inParens n l).bind fun (c, l) => (stmtAt main n inLoop (newlines l)).bind fun (a, l) => match after' "else" (overEnd l) with
      | some l => (stmtAt main n inLoop (newlines l)).map fun (b, l) => (.ite c a b, l)
      | none => some (.ite c a (.block []), l)
    | .op "while" :: l => (inParens n l).bind fun (c, l) => (stmtAt main n true (newlines l)).map fun (b, l) => (.loop c b (.block []), l)
    | .op "do" :: l => (stmtAt main n true (newlines l)).bind fun (b, l) => (after' "while" (overEnd l)).bind fun l => (inParens n l).bind fun (c, l) => ended' (.doWhile b c) l
    | .op "for" :: .op "(" :: .name x :: .op "in" :: .name a :: .op ")" :: l => (stmtAt main n true (newlines l)).map fun (b, l) => (.forIn x a b, l)
    | .op "for" :: l => (after' "(" l).bind fun l => (firstOf n l).bind fun (i, l) => (testOf n (newlines l)).bind fun (c, l) => (stepOf n (newlines l)).bind fun (s, l) => (stmtAt main n true (newlines l)).map fun (b, l) => (.block [i, .loop c b s], l)
    | .op "break" :: l => if inLoop then ended' .brk l else none
    | .op "continue" :: l => if inLoop then ended' .cont l else none
    | .op "next" :: l => if main then ended' .next l else none
    | .op "exit" :: l => if (endStmt l).isSome then ended' (.exit none) l else (exprAt n true true 0 l).bind fun (e, l) => ended' (.exit (some e)) l
    | l => (simpleAt n l).bind fun (s, l) => ended' s l
/-- statements up to the `}` -/
def blockAt (main : Bool) : Nat → Bool → List Word → Part (List Stmt)
  | 0, _, _ => none
  | n + 1, inLoop, l => match newlines l with
    | .op "}" :: l => some ([], l)
    | l => (stmtAt main n inLoop l).bind fun (s, l) => (blockAt main n inLoop l).map fun (ss, l) => (s :: ss, l)
end
/-- the action, if there is one; else the line is printed -/
def actionAt (n : Nat) (main : Bool) (l : List Word) : Part Stmt :=
  if l.head? = some (.op "{") then stmtAt main n false l else
  if !main then none else
  if l = [] then some (.print [], []) else (endStmt l).bind fun r => if r.head? = some (.op "}") then none else some (.print [], r)
def rulesAt : Nat → List Word → Option (List Rule)
  | 0, _ => none
  | n + 1, l =>
    let rule := fun (w : When) (main : Bool) (l : List Word) => (actionAt n main l).bind fun (s, l) => (rulesAt n l).map (⟨w, s⟩ :: ·)
    match l with
    | [] => some []
    | .op "\n" :: l => rulesAt n l
    | .op ";" :: l => rulesAt n l
    | .op "BEGIN" :: l => rule .begin false l
    | .op "END" :: l => rule .ends false l
    | .op "{" :: l => rule .always true (.op "{" :: l)
    | l => (exprAt n true true 0 l).bind fun (a, l) => match after' "," l with
      | some l => (exprAt n true true 0 (newlines l)).bind fun (b, l) => rule (.range a b) true l
      | none => rule (.expr a) true l

/-- the program of a text -/
def program (l : Bytes) : Option (List Rule) := (wordsOf maxSteps none l).bind fun ws => rulesAt maxSteps ws
