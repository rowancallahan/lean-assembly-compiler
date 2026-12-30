-- uses: AwkRead
/-! ## awk: running a program
### Values
A `field` is text from the input: it counts as a number if it looks like one. `none`: nothing has been put there. -/
inductive Val where
  | none
  | num (n : Int)
  | str (s : Bytes)
  | field (s : Bytes)
def Val.text : Val → Bytes
  | .none => []
  | .num n => intText n
  | .str s | .field s => s
/-- as a number; `cut`: digits behind the point may be cut off -/
def Val.toNum (cut : Bool) : Val → Except Reason Int
  | .none => .ok 0
  | .num n => .ok n
  | .str s | .field s => textNum cut s
def Val.isNum : Val → Bool
  | .none | .num _ => true
  | .str _ => false
  | .field s => looksNumber s
def Val.isTrue : Val → Bool
  | .none => false
  | .num n => n ≠ 0
  | .str s => s ≠ []
  | .field s => if looksNumber s then (match decimal s with | some (d, _) => d.m ≠ 0 | _ => false) else s ≠ []
def truth (b : Bool) : Val := .num (if b then 1 else 0)
def Cmp.holds (o : Cmp) (c : Ordering) : Bool := match o with
  | .lt => c = .lt
  | .le => c ≠ .gt
  | .eq => c = .eq
  | .ne => c ≠ .eq
  | .ge => c ≠ .lt
  | .gt => c = .gt
def orderText : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: s, b :: t => if a < b then .lt else if b < a then .gt else orderText s t
/-- two numbers as numbers, else as texts, byte by byte -/
def compareVals (a b : Val) : Except Reason Ordering :=
  if a.isNum && b.isNum then do return compare (← a.toNum false) (← b.toNum false) else .ok (orderText a.text b.text)

/-! ### Texts and patterns -/
def cutText (w : Bytes) (i j : Nat) : Bytes := (w.drop i).take (j - i)
/-- the pieces between blanks -/
def splitBlanks (w : Bytes) : List Bytes := go [] w
where go (a : Bytes) : Bytes → List Bytes
  | [] => if a = [] then [] else [a]
  | c :: l => if isBlank' c then (if a = [] then go [] l else a :: go [] l) else go (a ++ [c]) l
def splitChar (s : UInt8) (a : Bytes) : Bytes → List Bytes
  | [] => [a]
  | c :: l => if c = s then a :: splitChar s [] l else splitChar s (a ++ [c]) l
/-- The pieces between the matches of `p`, the first one from place `a` on; the search goes on at `b`. An empty match separates nothing -/
def splitPat (p : Pat) (w : Bytes) : Nat → Nat → Nat → List Bytes
  | 0, _, _ => []
  | n + 1, a, b => if w.length < b then [w.drop a] else match firstMatch p w b with
    | none => [w.drop a]
    | some (i, j) => if i = j then splitPat p w n a (j + 1) else cutText w a i :: splitPat p w n j j
/-- the pieces of a line; `fs`: what stands in FS -/
def splitBy (fs : Bytes) (w : Bytes) : Except Reason (List Bytes) := match fs with
  | [] => .ok (w.map ([·]))  -- every byte
  | [c] => .ok (if w = [] then [] else if c = 32 then splitBlanks w else splitChar c [] w)
  | fs => match awkPattern fs with
    | none => .error .pattern
    | some p => .ok (if w = [] then [] else splitPat p w (w.length + 2) 0 0)
/-- The new text of `sub` for the match `m`: `&` is the match; of k backslashes before a `&` every two are one, and one that is left over makes the `&` a plain one -/
def newText (m : Bytes) : Nat → Bytes → Bytes
  | k, [] => List.replicate k 92
  | k, c :: l => if c = 92 then newText m (k + 1) l else
    if c = 38 then List.replicate (k / 2) 92 ++ (if k % 2 = 1 then [38] else m) ++ newText m 0 l else List.replicate k 92 ++ [c] ++ newText m 0 l
/-- the text from place `a` on with its matches replaced, and how many there were; `u`: a match ended at `a`, an empty one there does not count -/
def replaceFrom (p : Pat) (r w : Bytes) (all : Bool) : Nat → Nat → Bool → Bytes × Nat
  | 0, _, _ => ([], 0)
  | n + 1, a, u => match firstMatch p w a with
    | none => (w.drop a, 0)
    | some (i, j) =>
      if u ∧ i = a ∧ j = a then (if a < w.length then (let r := replaceFrom p r w all n (a + 1) false; (cutText w a (a + 1) ++ r.1, r.2)) else ([], 0)) else
      let new := cutText w a i ++ newText (cutText w i j) 0 r
      if all then (let r := replaceFrom p r w all n j true; (new ++ r.1, r.2 + 1)) else (new ++ w.drop j, 1)
def findText (t : Bytes) : Nat → Bytes → Nat
  | k, w => if t.isPrefixOf w then k + 1 else match w with
    | [] => 0
    | _ :: w => findText t (k + 1) w
def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c
def upper (c : UInt8) : UInt8 := if 97 ≤ c && c ≤ 122 then c - 32 else c
def pad (c : UInt8) (n : Nat) (s : Bytes) : Bytes := List.replicate (n - s.length) c ++ s
/-- one `%` of a format: `-`, `0`, the width, the digits behind the point -/
structure Spec' where
  left : Bool
  zero : Bool
  width : Nat
  prec : Option Nat
def Spec'.put (f : Spec') (s : Bytes) : Bytes := if f.left then s ++ List.replicate (f.width - s.length) 32 else pad 32 f.width s
def Spec'.number (f : Spec') (n : Int) : Bytes :=
  let sign : Bytes := if n < 0 then [45] else []
  let d := if n = 0 ∧ f.prec = some 0 then [] else pad 48 (f.prec.getD 0) (digits n.natAbs)
  if f.zero && !f.left && f.prec.isNone then sign ++ pad 48 (f.width - sign.length) d else f.put (sign ++ d)
def readFlags (f : Spec') : Bytes → Spec' × Bytes
  | 45 :: l => readFlags { f with left := true } l
  | 48 :: l => readFlags { f with zero := true } l
  | l => (f, l)
/-- wider than this is refused -/
def maxWidth : Nat := 2 ^ 16
def formatted : Nat → Bytes → List Val → Except Reason Bytes
  | 0, _, _ => .ok []
  | _, [], _ => .ok []
  | n + 1, c :: l, vs =>
    if c ≠ 37 then return c :: (← formatted n l vs) else
    if l.head? = some 37 then return 37 :: (← formatted n l.tail vs) else
    let (f, l) := readFlags ⟨false, false, 0, none⟩ l
    let f := { f with width := valueOfDigits (l.takeWhile isDigit) }; let l := l.dropWhile isDigit
    let (f, l) := match l with
      | 46 :: l => ({ f with prec := some (valueOfDigits (l.takeWhile isDigit)) }, l.dropWhile isDigit)
      | l => (f, l)
    if maxWidth < f.width ∨ maxWidth < f.prec.getD 0 then .error .format else
    match l, vs with
    | c :: l, x :: vs => do
      let s ← (if c = 100 ∨ c = 105 then return f.number (← x.toNum true) else
        if c = 115 then return f.put (match f.prec with | some k => x.text.take k | none => x.text) else
        if c = 99 then (if x.isNum then do let k ← x.toNum true; return f.put [(k % 256).natAbs.toUInt8] else return f.put [x.text.headD 0]) else throw .format)
      return s ++ (← formatted n l vs)
    | _, _ => .error .format

/-! ### The state -/
structure Awk where
  vars : List (Bytes × Val)
  /-- the elements in the order in which they came in; `for (k in a)` takes them in this order -/
  arrays : List (Bytes × List (Bytes × Val))
  line : Val
  fields : List Val
  out : Bytes
  /-- the numbers of the range rules that have begun and not ended -/
  open' : List Nat
  status : Nat
abbrev M := StateT Awk (Except Reason)
def stop (r : Reason) : M α := throw r
def lift (x : Except Reason α) : M α := match x with | .ok a => pure a | .error r => throw r
def look (l : List (Bytes × α)) (k : Bytes) : Option α := (l.find? (·.1 = k)).map (·.2)
/-- a new key goes to the end -/
def store (l : List (Bytes × α)) (k : Bytes) (a : α) : List (Bytes × α) := if l.any (·.1 = k) then l.map (fun e => if e.1 = k then (k, a) else e) else l ++ [(k, a)]
/-- a name is a variable or an array, not both -/
def getVar (x : Bytes) : M Val := do
  let s ← get
  if (look s.arrays x).isSome then stop .program else
  if x = txt "NF" then return .num s.fields.length else return (look s.vars x).getD .none
def textOf (x : String) : M Bytes := return (← getVar (txt x)).text
def joined (sep : Bytes) : List Bytes → Bytes
  | [] => []
  | [a] => a
  | a :: l => a ++ sep ++ joined sep l
/-- a field was changed: `$0` is made of the fields again; it is a text then, also if it looks like a number -/
def rebuild (fs : List Val) : M Unit := do
  let sep ← textOf "OFS"
  modify fun s => { s with fields := fs, line := .str (joined sep (fs.map Val.text)) }
/-- as a line: a number is the text it prints as, one that looks like a number, so nothing can tell them apart -/
def Val.asLine : Val → Val
  | .num n => .field (intText n)
  | a => a
def setLine (a : Val) : M Unit := do
  let l ← lift (splitBy (← textOf "FS") a.text)
  modify fun s => { s with line := a.asLine, fields := l.map .field }
/-- more fields than this are refused -/
def maxFields : Nat := 2 ^ 16
def resize (fs : List Val) (n : Nat) : List Val := fs.take n ++ List.replicate (n - fs.length) (.field [])
def setVar (x : Bytes) (a : Val) : M Unit := do
  if x = txt "NF" then
    let n ← lift (a.toNum false)
    if n < 0 ∨ maxFields < n then stop .field else rebuild (resize (← get).fields n.natAbs)
  else if (look (← get).arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x a }
def getField (n : Int) : M Val := do
  let s ← get
  if n < 0 then stop .field else if n = 0 then return s.line else return (s.fields[n.natAbs - 1]?).getD (.field [])
def setField (n : Int) (a : Val) : M Unit := do
  if n < 0 ∨ maxFields < n then stop .field else if n = 0 then setLine a else
  let fs := (← get).fields
  rebuild ((resize fs (max fs.length n.natAbs)).set (n.natAbs - 1) a)
def getArray (a : Bytes) : M (List (Bytes × Val)) := do
  let s ← get
  if (look s.vars a).isSome ∨ a = txt "NF" then stop .program else return (look s.arrays a).getD []
def setArray (a : Bytes) (l : List (Bytes × Val)) : M Unit := do discard (getArray a); modify fun s => { s with arrays := store s.arrays a l }
def put' (o : Bytes) : M Unit := modify fun s => { s with out := s.out ++ o }
/-- what stands on the left of an `=` -/
inductive Left where
  | var (x : Bytes)
  | elem (a k : Bytes)
  | field (n : Int)
/-- an element that is read is there from then on -/
def Left.get : Left → M Val
  | .var x => getVar x
  | .field n => getField n
  | .elem a k => do
    let l ← getArray a
    match look l k with
    | some x => return x
    | none => setArray a (store l k .none); return .none
def Left.set : Left → Val → M Unit
  | .var x, b => setVar x b
  | .field n, b => setField n b
  | .elem a k, b => do setArray a (store (← getArray a) k b)

def needed (p : Option Pat) : M Pat := match p with
  | some p => return p
  | none => stop .pattern
/-- `sub` and `gsub`: in the place `x` the matches become `r` -/
def replaceIn (all : Bool) (p : Option Pat) (r : Bytes) (x : Left) : M Val := do
  let w := (← x.get).text; let p ← needed p
  let (w', k) := replaceFrom p r w all (2 * w.length + 2) 0 false
  if k ≠ 0 then x.set (.str w')
  return .num k

/-! ### Expressions
`n` is larger than the depth of the tree -/
mutual
def eval : Nat → Expr → M Val
  | 0, _ => stop .steps
  | n + 1, e => match e with
    | .num k => return .num k
    | .str s => return .str s
    | .ere p => return truth (firstMatch p (← get).line.text 0).isSome
    | .name _ | .index _ _ | .field _ => do (← leftOf n e).get
    | .paren e => eval n e
    | .assign o x e => do
      let x ← leftOf n x
      match o with
      | none => let a ← eval n e; x.set a; return a
      | some o => let b ← numOf n e; let a ← lift ((← x.get).toNum false); let c ← lift (compute o a b); x.set (.num c); return .num c
    | .incr pre d x => do
      let x ← leftOf n x; let a ← lift ((← x.get).toNum false); let b ← lift (compute .add a d)
      x.set (.num b); return .num (if pre then b else a)
    | .cond c a b => do if (← eval n c).isTrue then eval n a else eval n b
    | .or a b => do if (← eval n a).isTrue then return truth true else return truth (← eval n b).isTrue
    | .and a b => do if (← eval n a).isTrue then return truth (← eval n b).isTrue else return truth false
    | .not a => return truth !(← eval n a).isTrue
    | .isIn i a => do let k ← keyOf n i; return truth ((← getArray a).any (·.1 = k))
    | .fits no a p => do let w ← textAt n a; let p ← needed (← patAt' n p); return truth ((firstMatch p w 0).isSome != no)
    | .cmp o a b => do let a ← eval n a; let b ← eval n b; return truth (o.holds (← lift (compareVals a b)))
    | .cat a b => do let a ← textAt n a; return .str (a ++ (← textAt n b))
    | .calc' o a b => do let a ← numOf n a; let b ← numOf n b; return .num (← lift (compute o a b))
    | .neg a => return .num (-(← numOf n a))
    | .pos a => return .num (← numOf n a)
    | .call f args => match f, args with
      | "length", [] => return .num (← get).line.text.length
      | "length", [.name x] => do
        match look (← get).arrays x with
        | some l => return .num l.length
        | none => return .num (← getVar x).text.length
      | "length", [e] => return .num (← textAt n e).length
      | "substr", s :: m :: r => do
        let w ← textAt n s; let m ← numOf n m
        let w := w.drop (m.toNat - 1)
        match r with
        | l :: _ => return .str (w.take (← numOf n l).toNat)
        | [] => return .str w
      | "index", [s, t] => do let w ← textAt n s; return .num (findText (← textAt n t) 0 w)
      | "split", s :: .name a :: r => do
        let w ← textAt n s
        let l ← match r with
          | .ere p :: _ => pure (if w = [] then [] else splitPat p w (w.length + 2) 0 0)
          | e :: _ => do lift (splitBy (← textAt n e) w)
          | [] => do lift (splitBy (← textOf "FS") w)
        setArray a ((List.range l.length).map fun (k : Nat) => (intText (k + 1), .field (l[k]?.getD [])))
        return .num l.length
      | "sub", [p, r] => do replaceIn false (← patAt' n p) (← textAt n r) (.field 0)
      | "sub", [p, r, x] => do replaceIn false (← patAt' n p) (← textAt n r) (← leftOf n x)
      | "gsub", [p, r] => do replaceIn true (← patAt' n p) (← textAt n r) (.field 0)
      | "gsub", [p, r, x] => do replaceIn true (← patAt' n p) (← textAt n r) (← leftOf n x)
      | "match", [s, p] => do
        let w ← textAt n s; let p ← needed (← patAt' n p)
        let (i, l) : Int × Int := match firstMatch p w 0 with | some (i, j) => (i + 1, j - i) | none => (0, -1)
        setVar (txt "RSTART") (.num i); setVar (txt "RLENGTH") (.num l); return .num i
      | "tolower", [s] => return .str ((← textAt n s).map lower)
      | "toupper", [s] => return .str ((← textAt n s).map upper)
      | "sprintf", es => do match ← evalAll n es with
        | f :: l => return .str (← lift (formatted (f.text.length + 1) f.text l))
        | [] => stop .program
      -- the one place where a quotient may be no whole number
      | "int", [.calc' .div a b] => do let a ← numOf n a; let b ← numOf n b; if b = 0 then stop .zero else return .num (a.tdiv b)
      | "int", [e] => return .num (← lift ((← eval n e).toNum true))
      | _, _ => stop .program
def numOf : Nat → Expr → M Int
  | 0, _ => stop .steps
  | n + 1, e => do lift ((← eval n e).toNum false)
def textAt : Nat → Expr → M Bytes
  | 0, _ => stop .steps
  | n + 1, e => return (← eval n e).text
/-- `/x/` is a pattern itself, the text of anything else is read as one; `none`: it is wrong -/
def patAt' : Nat → Expr → M (Option Pat)
  | 0, _ => stop .steps
  | n + 1, e => match e with
    | .ere p => return some p
    | e => return awkPattern (← textAt n e)
def evalAll : Nat → List Expr → M (List Val)
  | 0, _ => stop .steps
  | _, [] => return []
  | n + 1, e :: es => do let a ← eval n e; return a :: (← evalAll n es)
/-- the text of `a[i, j]`'s place: `i SUBSEP j` -/
def keyOf : Nat → List Expr → M Bytes
  | 0, _ => stop .steps
  | n + 1, i => do let l ← evalAll n i; return joined (← textOf "SUBSEP") (l.map Val.text)
def leftOf : Nat → Expr → M Left
  | 0, _ => stop .steps
  | n + 1, e => match e with
    | .name x => return .var x
    | .index a i => return .elem a (← keyOf n i)
    | .field e => return .field (← numOf n e)
    | _ => stop .program
end

/-! ### Statements -/
inductive Flow where
  | on
  | brk
  | cont
  | next
  | exit
mutual
def exec : Nat → Stmt → M Flow
  | 0, _ => stop .steps
  | n + 1, s => match s with
    | .print [] => do put' ((← get).line.text ++ (← textOf "ORS")); return .on
    | .print es => do let l ← evalAll n es; put' (joined (← textOf "OFS") (l.map Val.text) ++ (← textOf "ORS")); return .on
    | .printf es => do
      match ← evalAll n es with
      | f :: l => put' (← lift (formatted (f.text.length + 1) f.text l))
      | [] => stop .program
      return .on
    | .expr e => do discard (eval n e); return .on
    | .block [] => return .on
    | .block (s :: l) => do match ← exec n s with
      | .on => exec n (.block l)
      | f => return f
    | .ite c a b => do if (← eval n c).isTrue then exec n a else exec n b
    | .loop c b t => do
      if !(← eval n c).isTrue then return .on
      match ← exec n b with
      | .on | .cont => do discard (exec n t); exec n (.loop c b t)
      | .brk => return .on
      | f => return f
    | .doWhile b c => do match ← exec n b with
      | .on | .cont => if (← eval n c).isTrue then exec n (.doWhile b c) else return .on
      | .brk => return .on
      | f => return f
    | .forIn x a b => do
      -- the keys that are there now
      rounds n x b ((← getArray a).map (·.1))
    | .brk => return .brk
    | .cont => return .cont
    | .next => return .next
    | .exit e => do
      match e with
      | some e => do let k ← numOf n e; modify fun s => { s with status := (k % 256).natAbs }
      | none => pure ()
      return .exit
    | .delete a none => do setArray a []; return .on
    | .delete a (some i) => do let k ← keyOf n i; setArray a ((← getArray a).filter (·.1 ≠ k)); return .on
/-- `x` becomes one key after the other, and `b` is run for each -/
def rounds : Nat → Bytes → Stmt → List Bytes → M Flow
  | 0, _, _, _ => stop .steps
  | _ + 1, _, _, [] => return .on
  | n + 1, x, b, k :: ks => do
    setVar x (.str k)
    match ← exec n b with
    | .on | .cont => rounds n x b ks
    | .brk => return .on
    | f => return f
end

/-! ### Rules -/
/-- `begin`, `ends`, or the rules for a line; `k`: the number of the first one -/
def runBlocks (n : Nat) (which : When → Bool) : List Rule → M Flow
  | [] => return .on
  | r :: rs => if which r.when' then do
      match ← exec n r.act with
      | .exit => return .exit
      | _ => runBlocks n which rs else runBlocks n which rs
/-- does the rule number k run for this line? -/
def applies (n k : Nat) : When → M Bool
  | .begin | .ends => return false
  | .always => return true
  | .expr e => return (← eval n e).isTrue
  | .range a b => do
    let begins := if (← get).open'.contains k then pure true else (return (← eval n a).isTrue)
    if ← begins then
      let ends := (← eval n b).isTrue
      modify fun s => { s with open' := if ends then s.open'.filter (· ≠ k) else if s.open'.contains k then s.open' else k :: s.open' }
      return true
    else return false
def runLine' (n : Nat) : Nat → List Rule → M Flow
  | _, [] => return .on
  | k, r :: rs => do
    if ← applies n k r.when' then
      match ← exec n r.act with
      | .exit => return .exit
      | .next => return .on
      | _ => runLine' n (k + 1) rs
    else runLine' n (k + 1) rs
def runLines (n : Nat) (rs : List Rule) : List Bytes → M Flow
  | [] => return .on
  | w :: ws => do
    setLine (.field w)
    for x in ["NR", "FNR"] do setVar (txt x) (.num (← lift (compute .add (← lift ((← getVar (txt x)).toNum false)) 1)))
    match ← runLine' n 0 rs with
    | .exit => return .exit
    | _ => runLines n rs ws
def runFiles (n : Nat) (rs : List Rule) : List (Bytes × Bytes) → M Flow
  | [] => return .on
  | (name, f) :: fs => do
    setVar (txt "FILENAME") (.field name); setVar (txt "FNR") (.num 0)
    match ← runLines n rs (lines f) with
    | .exit => return .exit
    | _ => runFiles n rs fs
def isBegin : When → Bool | .begin => true | _ => false
def isEnd : When → Bool | .ends => true | _ => false
/-- `exit` leads to the END rules; there it ends the run. Without a rule for lines or END the input is not read -/
def runAll (n : Nat) (rs : List Rule) (files : List (Bytes × Bytes)) : M Unit := do
  match ← runBlocks n isBegin rs with
  | .exit => pure ()
  | _ => if rs.all (isBegin ·.when') then return () else discard (runFiles n rs files)
  discard (runBlocks n isEnd rs)
def firstVars : List (Bytes × Val) := [(txt "NR", .num 0), (txt "FNR", .num 0), (txt "FS", .str (txt " ")), (txt "OFS", .str (txt " ")), (txt "ORS", .str [10]), (txt "SUBSEP", .str [28]), (txt "FILENAME", .none),
  (txt "RSTART", .num 0), (txt "RLENGTH", .num 0), (txt "CONVFMT", .str (txt "%.6g")), (txt "OFMT", .str (txt "%.6g"))]
/-- `-v NAME=TEXT`, in the order in which they stand -/
def given : List (UInt8 × Bytes) → List (Bytes × Val) → Option (List (Bytes × Val))
  | [], vs => some vs
  | (c, a) :: l, vs =>
    if c = 70 then (quoted false maxSteps a).bind fun r => given l (store vs (txt "FS") (.str r.1)) else
    let x := a.takeWhile (· ≠ 61); let r := a.dropWhile (· ≠ 61)
    if x = [] ∨ r = [] ∨ !x.all nameChar ∨ (x.head?.map isDigit).getD true ∨ missing.any (txt · = x) ∨ keywords.any (txt · = x) ∨ functions.any (txt · = x) ∨ x = txt "NF" then none else
    (quoted false maxSteps r.tail).bind fun r => given l (store vs x (.field r.1))
/-- what a tool with `-- status: reason` answers; `reason`: `out` says why it stopped and goes to stderr -/
structure Answer where
  status : UInt8
  reason : Bool
  out : Bytes
/-- the bytes of the program: the text, 1 for a reason, the status -/
def Answer.bytes (a : Answer) : Bytes := a.out ++ [if a.reason then 1 else 0, a.status]
/-- `awk [-F SEP] [-v NAME=TEXT ..] PROGRAM [FILE ..]`; the operands behind the program are the names of the files; without one there is one file, the standard input. Status 2 and only the reason if the run stops -/
def spec (args files : List Bytes) : Answer :=
  let wrong := fun (r : Reason) => Answer.mk 2 true (txt "awk: " ++ r.text ++ [10])
  match options [] [70, 118] [] args with
  | some (l, p :: names) => match program p with
    | none => wrong .program
    | some p => match given l firstVars with
      | none => wrong .program
      | some vs =>
        let start : Awk := ⟨vs, [], .field [], [], [], [], 0⟩
        match (runAll maxSteps p ((if names = [] then [[]] else names).zip files)).run start with
        | .error r => wrong r
        | .ok (_, s) => ⟨s.status.toUInt8, false, s.out⟩
  | _ => wrong .program
