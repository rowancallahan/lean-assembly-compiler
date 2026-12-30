-- uses: Longest Reading Print Text OptSpec
/-! ## awk: numbers, and what a program text means
### Numbers
This awk calculates with whole numbers from -2^53 to 2^53. There real awks, which use floating point, are exact too. Everything else stops the run with a reason. Only this part knows what a number is; the rest calls it. -/
def txt (s : String) : Bytes := s.toUTF8.toList
/-- why a run stops -/
inductive Reason where
  | program
  | notWhole (what : Bytes)
  | large (what : Bytes)
  | zero
  | field
  | format
  | pattern
  | steps
def Reason.text : Reason → Bytes
  | .program => txt "the program is wrong, or it uses something that this awk does not have"
  | .notWhole w => w ++ txt " is not a whole number; this awk calculates with whole numbers only"
  | .large w => w ++ txt " is too large; this awk calculates with whole numbers up to 2^53"
  | .zero => txt "division by zero"
  | .field => txt "there is no such field"
  | .format => txt "this format is wrong, or this awk does not have it"
  | .pattern => txt "this pattern is wrong"
  | .steps => txt "too many steps"
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def isBlank' (c : UInt8) : Bool := c == 32 || c == 9 || c == 10
def intText (n : Int) : Bytes := if n < 0 then 45 :: digits n.natAbs else digits n.natAbs
def inRange (n : Int) : Bool := n.natAbs ≤ 2 ^ 53
def checked (n : Int) (what : Bytes) : Except Reason Int := if inRange n then .ok n else .error (.large what)
/-- a decimal number as it is written: `m` · 10^`e`; `neg`: with a minus -/
structure Decimal where
  neg : Bool
  m : Nat
  e : Int
def valueOfDigits (l : Bytes) : Nat := l.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
/-- the longest number at the start of the text, and what is behind it; `none`: there is none -/
def unsigned (l : Bytes) : Option (Nat × Int × Bytes) :=
  let a := l.takeWhile isDigit; let r := l.dropWhile isDigit
  let (b, r) := match r with
    | 46 :: r' => (r'.takeWhile isDigit, r'.dropWhile isDigit)
    | _ => ([], r)
  if a = [] ∧ b = [] then none else
  let k : Int := -b.length
  let (k, r) := match r with
    | c :: r' => if c = 101 ∨ c = 69 then
        let (neg, d) := match r' with | 45 :: d => (true, d) | 43 :: d => (false, d) | d => (false, d)
        if d.takeWhile isDigit = [] then (k, r) else (if neg then k - valueOfDigits (d.takeWhile isDigit) else k + valueOfDigits (d.takeWhile isDigit), d.dropWhile isDigit) else (k, r)
    | [] => (k, r)
  some (valueOfDigits (a ++ b), k, r)
/-- the same behind blanks and a sign -/
def decimal (l : Bytes) : Option (Decimal × Bytes) :=
  let l := l.dropWhile isBlank'
  let (neg, r) := match l with | 45 :: r => (true, r) | 43 :: r => (false, r) | r => (false, r)
  (unsigned r).map fun (m, e, r) => (⟨neg, m, e⟩, r)
/-- the whole number, without what stands behind the point; `none`: too large. `exact`: nothing was cut off -/
def Decimal.whole (d : Decimal) : Option (Int × Bool) :=
  if d.m = 0 then some (0, true) else
  if 0 ≤ d.e then (if 20 < d.e then none else let n := d.m * 10 ^ d.e.natAbs; if n ≤ 2 ^ 53 then some (if d.neg then -n else n, true) else none) else
  if (digits d.m).length ≤ d.e.natAbs then some (0, false) else
  let n := d.m / 10 ^ d.e.natAbs
  if n ≤ 2 ^ 53 then some (if d.neg then -n else n, d.m % 10 ^ d.e.natAbs = 0) else none
/-- the number that a text begins with, 0 if it begins with none; `cut`: digits behind the point may be cut off -/
def textNum (cut : Bool) (l : Bytes) : Except Reason Int := match decimal l with
  | none => .ok 0
  | some (d, r) => match d.whole with
    | none => .error (.large (l.take (l.length - r.length)))
    | some (n, exact) => if exact || cut then .ok n else .error (.notWhole (l.take (l.length - r.length)))
/-- the text is a number, with blanks around it -/
def looksNumber (l : Bytes) : Bool := match decimal l with
  | some (_, r) => r.all isBlank'
  | none => false
inductive Op where
  | add
  | sub
  | mul
  | div
  | mod
  | pow
deriving DecidableEq
def Op.text : Op → Bytes
  | .add => txt " + "
  | .sub => txt " - "
  | .mul => txt " * "
  | .div => txt " / "
  | .mod => txt " % "
  | .pow => txt " ^ "
def compute (o : Op) (a b : Int) : Except Reason Int :=
  let what := intText a ++ o.text ++ intText b
  match o with
  | .add => checked (a + b) what
  | .sub => checked (a - b) what
  | .mul => checked (a * b) what
  | .div => if b = 0 then .error .zero else if a.tmod b = 0 then .ok (a.tdiv b) else .error (.notWhole what)
  | .mod => if b = 0 then .error .zero else .ok (a.tmod b)
  | .pow =>
    if b < 0 then (if a = 1 then .ok 1 else if a = -1 then .ok (if b % 2 = 0 then 1 else -1) else if a = 0 then .error .zero else .error (.notWhole what)) else
    if a = 0 ∨ a = 1 then .ok (if b = 0 then 1 else a) else if a = -1 then .ok (if b % 2 = 0 then 1 else -1) else
    if 53 < b then .error (.large what) else checked (a ^ b.natAbs) what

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
    if c = 34 then (match quoted true (l.length + 1) l with | none => none | some (s, r) => go (.str s) r) else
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
        if c = 47 ∧ (before.map endsValue).getD false = false then (match slashed' l with | none => none | some (s, r) => go (.ere s) r) else
        match signs.find? (fun s => (txt s).isPrefixOf (c :: l)) with
        | some s => if s = "**" ∨ s = "**=" ∨ s = ">>" then none else go (.op s) (l.drop ((txt s).length - 1))
        | none => none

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
def awkPattern (l : Bytes) : Option Pat := (ereText (l.length + 1) l).bind fun l => patternOf .extended false l true

/-! ### Trees -/
inductive Cmp where
  | lt
  | le
  | eq
  | ne
  | ge
  | gt
deriving DecidableEq
inductive Expr where
  | num (n : Int)
  | str (s : Bytes)
  | ere (p : Pat)
  | name (s : Bytes)
  | index (a : Bytes) (i : List Expr)
  | field (e : Expr)
  | assign (o : Option Op) (x e : Expr)
  /-- `++x` (`pre`), `x++`; `by'` is 1 or -1 -/
  | incr (pre : Bool) (by' : Int) (x : Expr)
  | cond (c a b : Expr)
  | or (a b : Expr)
  | and (a b : Expr)
  | not (a : Expr)
  | isIn (i : List Expr) (a : Bytes)
  | fits (no : Bool) (a p : Expr)
  | cmp (o : Cmp) (a b : Expr)
  | cat (a b : Expr)
  | calc' (o : Op) (a b : Expr)
  | neg (a : Expr)
  | pos (a : Expr)
  /-- `(x)`: nothing can be assigned to it -/
  | paren (a : Expr)
  | call (f : String) (args : List Expr)
inductive Stmt where
  | print (es : List Expr)
  | printf (es : List Expr)
  | expr (e : Expr)
  | block (l : List Stmt)
  | ite (c : Expr) (a b : Stmt)
  /-- before each round `c`, behind it `s`, also after `continue` -/
  | loop (c : Expr) (b s : Stmt)
  | doWhile (b : Stmt) (c : Expr)
  | forIn (x a : Bytes) (b : Stmt)
  | brk
  | cont
  | next
  | exit (e : Option Expr)
  | delete (a : Bytes) (i : Option (List Expr))
/-- when a rule runs -/
inductive When where
  | begin
  | ends
  | always
  | expr (e : Expr)
  | range (a b : Expr)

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
    | 11 => match l with
      | .op "++" :: l => (exprAt n gt false 12 l).bind fun (x, l) => if isLeft x then some (.incr true 1 x, l) else none
      | .op "--" :: l => (exprAt n gt false 12 l).bind fun (x, l) => if isLeft x then some (.incr true (-1) x, l) else none
      | l => match exprAt n gt false 12 l with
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
      | .fn "length" :: l => match l with
        | .op "(" :: .op ")" :: l => some (.call "length" [], l)
        | .op "(" :: l => match argsAt n true l with
          | some ([e], .op ")" :: l) => some (.call "length" [e], l)
          | _ => none
        | l => some (.call "length" [], l)
      | .fn f :: .op "(" :: l => match argsAt n true l with
        | some (es, .op ")" :: l) => if arity f es.length then some (.call f es, l) else none
        | _ => none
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
def ended' (s : Stmt) (l : List Word) : Part Stmt := (endStmt l).map (s, ·)
/-- `print a, b` or `print (a, b)`. `print a > b` would write to a file: refused, for the `>` is left over -/
def printArgs (n : Nat) (l : List Word) : Part (List Expr) :=
  if (endStmt l).isSome then some ([], l) else match l with
  | .op "(" :: l' => match argsAt n true l' with
    | some (_ :: _ :: _, .op ")" :: .op "in" :: _) => argsAt n false l
    | some (e :: e' :: es, .op ")" :: l) => some (e :: e' :: es, l)
    | _ => argsAt n false l
  | l => argsAt n false l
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
def inParens (n : Nat) : List Word → Part Expr
  | .op "(" :: l => match exprAt n true true 0 l with
    | some (e, .op ")" :: l) => some (e, l)
    | _ => none
  | _ => none
mutual
/-- `inLoop`: `break` and `continue` have a loop around them; `main`: `next` is allowed -/
def stmtAt (main : Bool) : Nat → Bool → List Word → Part Stmt
  | 0, _, _ => none
  | n + 1, inLoop, l =>
    match l with
    | .op "{" :: l => (blockAt main n inLoop l).map fun (ss, l) => (.block ss, l)
    | .op ";" :: l => some (.block [], l)
    | .op "if" :: l => match inParens n l with
      | none => none
      | some (c, l) => match stmtAt main n inLoop (newlines l) with
        | none => none
        | some (a, l) =>
          let l' := match newlines l with | .op ";" :: l => newlines l | l => l
          match l' with
          | .op "else" :: l => (stmtAt main n inLoop (newlines l)).map fun (b, l) => (.ite c a b, l)
          | _ => some (.ite c a (.block []), l)
    | .op "while" :: l => (inParens n l).bind fun (c, l) => (stmtAt main n true (newlines l)).map fun (b, l) => (.loop c b (.block []), l)
    | .op "do" :: l => match stmtAt main n true (newlines l) with
      | none => none
      | some (b, l) =>
        let l' := match newlines l with | .op ";" :: l => newlines l | l => l
        match l' with
        | .op "while" :: l => (inParens n l).bind fun (c, l) => ended' (.doWhile b c) l
        | _ => none
    | .op "for" :: .op "(" :: .name x :: .op "in" :: .name a :: .op ")" :: l => (stmtAt main n true (newlines l)).map fun (b, l) => (.forIn x a b, l)
    | .op "for" :: .op "(" :: l =>
      let first : Part Stmt := match l with
        | .op ";" :: l => some (.block [], l)
        | l => (simpleAt n l).bind fun (s, l) => match l with | .op ";" :: l => some (s, l) | _ => none
      let test := fun (l : List Word) => (match newlines l with
        | .op ";" :: l => some (.num 1, l)
        | l => (exprAt n true true 0 l).bind fun (c, l) => match l with | .op ";" :: l => some (c, l) | _ => none : Part Expr)
      let step := fun (l : List Word) => (match newlines l with
        | .op ")" :: l => some (.block [], l)
        | l => (simpleAt n l).bind fun (s, l) => match l with | .op ")" :: l => some (s, l) | _ => none : Part Stmt)
      first.bind fun (i, l) => (test l).bind fun (c, l) => (step l).bind fun (s, l) => (stmtAt main n true (newlines l)).map fun (b, l) => (.block [i, .loop c b s], l)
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
structure Rule where
  when' : When
  act : Stmt
/-- the action, if there is one; else the line is printed -/
def actionAt (n : Nat) (main : Bool) : List Word → Part Stmt
  | .op "{" :: l => stmtAt main n false (.op "{" :: l)
  | l => if main then match l with
    | [] => some (.print [], [])
    | l => (endStmt l).bind fun r => if r.head? = some (.op "}") then none else some (.print [], r) else none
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
    | l => match exprAt n true true 0 l with
      | none => none
      | some (a, .op "," :: l) => (exprAt n true true 0 (newlines l)).bind fun (b, l) => rule (.range a b) true l
      | some (a, l) => rule (.expr a) true l

/-! ### Names
A name is a variable or an array, not both -/
inductive Use where
  | var (s : Bytes)
  | array (s : Bytes)
deriving DecidableEq
mutual
def Expr.uses : Expr → List Use
  | .num _ | .str _ | .ere _ => []
  | .name s => [.var s]
  | .index a i => .array a :: usesAll i
  | .field e | .neg e | .pos e | .not e | .paren e => e.uses
  | .incr _ _ e => e.uses
  | .assign _ a b | .or a b | .and a b | .fits _ a b | .cmp _ a b | .cat a b | .calc' _ a b => a.uses ++ b.uses
  | .cond a b c => a.uses ++ b.uses ++ c.uses
  | .isIn i a => .array a :: usesAll i
  | .call f args => match f, args with
    | "length", [.name _] => []  -- both are allowed
    | "split", s :: .name a :: r => .array a :: s.uses ++ usesAll r
    | _, args => usesAll args
def usesAll : List Expr → List Use
  | [] => []
  | e :: es => e.uses ++ usesAll es
end
mutual
def Stmt.uses : Stmt → List Use
  | .print es | .printf es => usesAll es
  | .expr e => e.uses
  | .block l => usesStmts l
  | .ite c a b => c.uses ++ a.uses ++ b.uses
  | .loop c b s => c.uses ++ b.uses ++ s.uses
  | .doWhile b c => b.uses ++ c.uses
  | .forIn x a b => .var x :: .array a :: b.uses
  | .brk | .cont | .next => []
  | .exit e => (e.map Expr.uses).getD []
  | .delete a i => .array a :: (i.map usesAll).getD []
def usesStmts : List Stmt → List Use
  | [] => []
  | s :: l => s.uses ++ usesStmts l
end
def Rule.uses (r : Rule) : List Use := r.act.uses ++ match r.when' with
  | .expr e => e.uses
  | .range a b => a.uses ++ b.uses
  | _ => []
/-- the variables that awk itself sets or reads -/
def ownNames : List String := ["NR", "NF", "FNR", "FS", "OFS", "ORS", "SUBSEP", "FILENAME", "RSTART", "RLENGTH", "CONVFMT", "OFMT"]
mutual
/-- `split(s, 3)`, `sub(/a/, "b", 3)` and the like are wrong -/
def Expr.good : Expr → Bool
  | .num _ | .str _ | .ere _ | .name _ => true
  | .index _ i | .isIn i _ => goodAll i
  | .field e | .neg e | .pos e | .not e | .paren e | .incr _ _ e => e.good
  | .assign _ a b | .or a b | .and a b | .fits _ a b | .cmp _ a b | .cat a b | .calc' _ a b => a.good && b.good
  | .cond a b c => a.good && b.good && c.good
  | .call f args => goodAll args && match f, args with
    | "split", _ :: a :: _ => (match a with | .name _ => true | _ => false)
    | "sub", [_, _, x] | "gsub", [_, _, x] => isLeft x
    | _, _ => true
def goodAll : List Expr → Bool
  | [] => true
  | e :: es => e.good && goodAll es
end
mutual
def Stmt.good : Stmt → Bool
  | .print es | .printf es => goodAll es
  | .expr e => e.good
  | .block l => goodStmts l
  | .ite c a b => c.good && a.good && b.good
  | .loop c b s => c.good && b.good && s.good
  | .doWhile b c => b.good && c.good
  | .forIn _ _ b => b.good
  | .brk | .cont | .next => true
  | .exit e => (e.map Expr.good).getD true
  | .delete _ i => (i.map goodAll).getD true
def goodStmts : List Stmt → Bool
  | [] => true
  | s :: l => s.good && goodStmts l
end
def Rule.good (r : Rule) : Bool := r.act.good && match r.when' with
  | .expr e => e.good
  | .range a b => a.good && b.good
  | _ => true
structure Program where
  rules : List Rule
  arrays : List Bytes
/-- the program of a text -/
def program (l : Bytes) : Option Program :=
  match (wordsOf (l.length + 1) none l).bind fun ws => rulesAt (16 * (ws.length + 1)) ws with
  | none => none
  | some rs =>
    let us := rs.flatMap Rule.uses; let as := us.filterMap fun u => match u with | .array a => some a | _ => none
    if rs.all Rule.good && as.all (fun a => !us.contains (.var a) && !ownNames.any (txt · = a)) then some ⟨rs, as⟩ else none
