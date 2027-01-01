/- DoTrial.lean: TRIAL rules for `Id.run do` with `let mut`, `x := e`, `if` without `else`, `for`, `break`, `continue`, `return` (Testing/notes/FOR.md), outside of the compiler: text to text.
`lean --run DoTrial.lean FILE ..`: per file the program without `do` (each loop a def with fuel in front of its def), or `REFUSED why`.  loops.py has Lean judge both sides.
The shape: `C ctx sts end`: the term for the statements `sts`, where `end` says what the end of the block is.  A branch that can both leave and go on hands back a flag, so nothing is written twice.
What is written is in the form that nano's later stages take today (Testing/notes/FOR_TODAY.md): several values are a hidden STRUCTURE (one: itself; none: the number 0), its parts are names and never calculations;
the parameters of a loop's def stand behind the fuel and the number of the round; a branch that gives several values is a def of its own; the bounds get names first. -/
structure Tok where
  s : String
  c : Nat       -- column
  nl : Bool     -- the first one of its line
  sp : Bool := false     -- a space or a line end in front of it
deriving Inhabited
abbrev M := Except String

partial def lex (l : List Char) (c : Nat) (nl : Bool) (o : List Tok) (sp : Bool := true) : M (List Tok) :=
  let word (ch : Char) := ch.isAlphanum || ch == '_' || ch == '\'' || ch == '.' || ch == '!'
  match l with
  | [] => .ok o.reverse
  | '\n' :: r => lex r 0 true o true
  | ' ' :: r => lex r (c + 1) nl o true
  | '-' :: '-' :: r => lex (r.dropWhile (· != '\n')) c nl o true
  | ch :: r =>
    if ch.isAlphanum || ch == '_' then let w := l.takeWhile word; lex (l.drop w.length) (c + w.length) false (⟨String.ofList w, c, nl, sp⟩ :: o) false
    else
      let two := String.ofList (l.take 2); let three := String.ofList (l.take 3)
      if three ∈ ["<<<", ">>>", "&&&", "|||", "^^^"] then lex (l.drop 3) (c + 3) false (⟨three, c, nl, sp⟩ :: o) false
      else if two ∈ [":=", "==", "!=", "<=", ">=", "&&", "||", "=>", "->"] then lex (l.drop 2) (c + 2) false (⟨two, c, nl, sp⟩ :: o) false
      else lex r (c + 1) false (⟨String.singleton ch, c, nl, sp⟩ :: o) false

inductive It | range (a b : List String) | arr (v : String)
inductive St
  | lt (mu : Bool) (p : List String) (ty : Option String) (e : List String)
  | asg (p : List String) (e : List String)
  | ite (c : List String) (a b : List St)
  | for_ (x : String) (it : It) (b : List St)
  | brk | cont | ret (e : List String) | ex (e : List String)
deriving Inhabited

def bad : List String := ["let", "match", "fun", "do", "for", "have", "where", "mut", "break", "continue", "return", "unless", "while", "repeat", "in", "def", "=>", "|"]
def isName (s : String) : Bool := (s.front.isAlpha || s.front == '_') && s.toList.all (fun c => c.isAlphanum || c == '_' || c == '\'') && !bad.contains s && s != "if" && s != "then" && s != "else"

/-- an expression: up to a word that starts a line at column `≤ col`, a `;`, or (outside brackets) a `then`, `else`, `do`, `]`-like closer that it did not open -/
partial def expr (col : Nat) (ts : List Tok) (d ifs : Nat) (o : List String) : M (List String × List Tok) :=
  let fin := if o.isEmpty then throw "an expression is missing" else if d ≠ 0 then throw "an open bracket" else pure (o.reverse, ts)
  match ts with
  | [] => fin
  | t :: r =>
    if t.nl && t.c ≤ col then fin
    else if t.s == ";" && d == 0 then fin
    else if t.s == "if" then expr col r d (ifs + 1) (t.s :: o)
    else if t.s == "then" && ifs == 0 then fin
    else if t.s == "else" && d == 0 && ifs == 0 then fin
    else if t.s == "else" then expr col r d (ifs - 1) (t.s :: o)
    else if t.s == "do" && d == 0 then fin
    else if bad.contains t.s then throw s!"`{t.s}` in an expression"
    else if t.s == ":=" then throw "`:=` in an expression"
    else if t.s == "(" || t.s == "[" then expr col r (d + 1) ifs ((if t.sp || o.isEmpty then t.s else "\x01" ++ t.s) :: o)
    else if t.s == ")" || t.s == "]" then (if d == 0 then fin else expr col r (d - 1) ifs ((if t.sp || o.isEmpty then t.s else "\x01" ++ t.s) :: o))
    else expr col r d ifs ((if t.sp || o.isEmpty then t.s else "\x01" ++ t.s) :: o)

partial def upto (k : String) (d : Nat) (ts : List Tok) (o : List String) : M (List String × List Tok) := match ts with
  | [] => throw s!"`{k}` is missing"
  | t :: r => if d == 0 && t.s == k then pure (o.reverse, r) else if bad.contains t.s then throw s!"`{t.s}` before `{k}`" else upto k (if t.s == "(" || t.s == "[" then d + 1 else if t.s == ")" || t.s == "]" then d - 1 else d) r (t.s :: o)

/-- `x` or `(x, y, ..)` in front of a `:=` or `:` -/
def pat (ts : List Tok) : Option (List String × List Tok) := match ts with
  | t :: r => if isName t.s then some ([t.s], r) else if t.s == "(" then
      let rec go : List Tok → List String → Option (List String × List Tok)
        | a :: b :: r, o => if isName a.s then (if b.s == "," then go r (a.s :: o) else if b.s == ")" && o.length > 0 then some ((a.s :: o).reverse, r) else none) else none
        | _, _ => none
      go r [] else none
  | [] => none

mutual
/-- a block: its first word on a new line right of `out` sets the column of all its statements; or statements on the same line, with `;` between them -/
partial def block (out : Nat) (ts : List Tok) : M (List St × List Tok) := match ts with
  | [] => throw "an empty block"
  | t :: _ => if t.nl then (if t.c ≤ out then throw "an empty block" else stmts t.c true ts []) else stmts t.c true ts []
partial def stmts (col : Nat) (first : Bool) (ts : List Tok) (o : List St) : M (List St × List Tok) := match ts with
  | [] => pure (o.reverse, [])
  | t :: r =>
    if t.s == ";" && !first then (match r with | u :: _ => if u.nl && u.c < col then pure (o.reverse, r) else if u.nl && u.c > col then throw "a statement further right" else do let (s, r') ← stmt col r; stmts col false r' (s :: o) | [] => pure (o.reverse, []))
    else if first then do let (s, r') ← stmt col ts; stmts col false r' (s :: o)
    else if t.nl && t.c == col then do let (s, r') ← stmt col ts; stmts col false r' (s :: o)
    else pure (o.reverse, ts)
partial def stmt (col : Nat) (ts : List Tok) : M (St × List Tok) := match ts with
  | [] => throw "a statement is missing"
  | t :: r => do
    if t.s == "let" then
      let (mu, r) := match r with | m :: r' => if m.s == "mut" then (true, r') else (false, r) | [] => (false, r)
      let some (p, r) := pat r | throw "a `let` with another pattern"
      let (ty, r) ← (match r with | c :: r' => if c.s == ":" then (do let (w, r2) ← upto ":=" 0 r' []; pure (some (" ".intercalate w), r2)) else if c.s == ":=" then pure (none, r') else throw "a `let` without `:=`" | [] => throw "a `let` without `:=`")
      let (e, r) ← expr col r 0 0 []; pure (.lt mu p ty e, r)
    else if t.s == "if" then
      let (c, r) ← expr col r 0 0 []
      let th :: r := r | throw "`then` is missing"
      if th.s ≠ "then" then throw "`then` is missing"
      let (a, r) ← block col r
      match r with
      | e :: r' =>
        if e.s == "else" && (!e.nl || e.c ≥ col) then
          (match r' with
           | i :: _ => if i.s == "if" && !i.nl then (do let (s, r2) ← stmt col r'; pure (.ite c a [s], r2)) else (do let (b, r2) ← block col r'; pure (.ite c a b, r2))
           | [] => throw "an empty block")
        else pure (.ite c a [], r)
      | [] => pure (.ite c a [], r)
    else if t.s == "unless" then
      let (c, r) ← expr col r 0 0 []
      let d :: r := r | throw "`do` is missing"
      if d.s ≠ "do" then throw "`do` is missing"
      let (b, r) ← block col r; pure (.ite c [] b, r)
    else if t.s == "for" then
      let x :: i :: r := r | throw "`for` with another variable"
      if !isName x.s || i.s ≠ "in" then throw "`for` with another variable"
      let (it, r) ← (match r with
        | b :: r' => if b.s == "[" then (do
              let (a, r2) ← upto ":" 0 r' []; let (e, r3) ← upto "]" 0 r2 []; if e.contains ":" then throw "a range with a step"; if e.isEmpty then throw "a range without an end"
              pure (It.range (if a.isEmpty then ["0"] else a) e, r3))
            else if isName b.s then pure (It.arr b.s, r') else throw "`for` over an expression"
        | [] => throw "`for` over nothing")
      let d :: r := r | throw "`do` is missing"
      if d.s ≠ "do" then throw "`do` is missing"
      let (b, r) ← block col r; pure (.for_ x.s it b, r)
    else if t.s == "break" then pure (.brk, r) else if t.s == "continue" then pure (.cont, r)
    else if t.s == "return" then do let (e, r) ← expr col r 0 0 []; pure (.ret e, r)
    else match pat ts with
      | some (p, a :: r') => if a.s == ":=" then (do let (e, r2) ← expr col r' 0 0 []; pure (.asg p e, r2)) else (do let (e, r2) ← expr col ts 0 0 []; pure (.ex e, r2))
      | _ => do let (e, r2) ← expr col ts 0 0 []; pure (.ex e, r2)
end

/-! ## what a block does -/
mutual
/-- the variables of outside that the statements change, in the order of the text; `loc`: names bound inside -/
partial def chg (loc : List String) : List St → List String
  | [] => []
  | .lt _ p _ _ :: r => chg (p ++ loc) r
  | .asg p _ :: r => (p.filter fun x => !loc.contains x) ++ chg loc r
  | .ite _ a b :: r => chg loc a ++ chg loc b ++ chg loc r
  | .for_ x _ b :: r => chg (x :: loc) b ++ chg loc r
  | _ :: r => chg loc r
/-- it may leave the block other than at its end; `inl`: inside a loop of its own, where only `return` counts -/
partial def leaves (inl : Bool) (l : List St) : Bool := l.any fun
  | .brk => !inl | .cont => !inl | .ret _ => true | .ite _ a b => leaves inl a || leaves inl b | .for_ _ _ b => leaves true b | _ => false
/-- it never reaches its end -/
partial def never (l : List St) : Bool := match l.getLast? with
  | some .brk => true | some .cont => true | some (.ret _) => true | some (.ite _ a b) => never a && never b | _ => false
end
partial def rets (l : List St) : Bool := l.any fun | .ret _ => true | .ite _ a b => rets a || rets b | .for_ _ _ b => rets b | _ => false
/-- every name that a `let` or a `for` of these statements binds: if it is also a parameter of the loop, the next round needs the parameter under another name -/
partial def binds (l : List St) : List String := l.flatMap fun
  | .lt _ p _ _ => p | .ite _ a b => binds a ++ binds b | .for_ x _ c => x :: binds c | _ => []
partial def words (l : List St) : List String := l.flatMap fun
  | .lt _ _ _ e => e | .asg p e => p ++ e | .ite c a b => c ++ words a ++ words b | .ret e => e | .ex e => e
  | .for_ _ (.range a b) c => a ++ b ++ words c | .for_ _ (.arr v) c => v :: words c | _ => []

structure V where
  n : String
  ty : Option String
  mu : Bool
def dedup (l : List String) : List String := l.foldl (fun o x => if o.contains x then o else o ++ [x]) []
def tup (l : List String) : String := match l with | [] => "()" | [x] => x | l => "(" ++ ", ".intercalate l ++ ")"
def J (e : List String) : String := (" ".intercalate e).replace " \x01" ""
/-- the head of a word with dots: `x` of `x.toUInt64` -/
def base (w : String) : String := String.ofList ((w.toList.filter (· != '\x01')).takeWhile (· != '.'))
def tyOf (env : List V) (e : List String) : Option String := match e with | [x] => (env.find? (·.n == x)).bind (·.ty) | _ => none

/-- the values that a loop or a branch hands back, as names with their types.  `term`: written down; `rt`: their type; `st`: the structure for it, if it needs one -/
structure Out where
  k : Nat
  f : String
  g : Bool := false         -- the flag in front
  r : Option String := none -- an `Option` of this type
  w : List (String × String)
def Out.names (o : Out) : List (String × String) := (if o.g then [("g__", "Nat")] else []) ++ (match o.r with | some R => [("r__", "Option " ++ (if R.contains ' ' then s!"({R})" else R))] | none => []) ++ o.w
def Out.rt (o : Out) : String := match o.names with | [] => "Nat" | [(_, t)] => t | _ => s!"S{o.k}__{o.f}"
def Out.st (o : Out) : String := if o.names.length < 2 then "" else s!"structure {o.rt} where\n" ++ String.join (o.names.map fun (x, t) => s!"  {x} : {t}\n")
def Out.term (o : Out) (g r : String) : String :=
  let l := (if o.g then [g] else []) ++ (if o.r.isSome then [r] else []) ++ o.w.map (·.1); match l with | [] => "0" | [x] => x | l => "⟨" ++ ", ".intercalate l ++ "⟩"
/-- the value of `run` is taken apart: the variables get their names back; `k` gets the words for the flag and the `Option` -/
def Out.open_ (o : Out) (run : String) (k : String → String → String) : String :=
  let q := s!"q{o.k}__"
  match o.names with
  | [] => s!"let {q} : Nat := {run}; {k "0" "none"}"
  | [(x, t)] => if o.r.isSome || o.g then s!"let {q} : {t} := {run}; {k q q}" else s!"let {x} : {t} := {run}; {k "0" "none"}"
  | _ => s!"let {q} := {run}; " ++ String.join (o.w.map fun (x, t) => s!"let {x} : {t} := {q}.{x}; ") ++ k s!"{q}.g__" s!"{q}.r__"

/-- what the end of a block is -/
inductive End
  | top                                        -- of the def: there must be a value
  | round (call : List String → String) (o : Out)     -- of a loop's body: the next round
  | vars (o : Out)                             -- of a branch that goes on: its variables
  | flag (o : Out)                             -- of a branch that may leave: 0 went on, 1 `break`, 2 `continue`, 3 `return`
abbrev G := StateT (Nat × List String) M       -- the number of the next loop, the hidden defs so far
def fresh : G Nat := do let (k, D) ← get; set (k + 1, D); pure k
def emit (d : String) : G Unit := modify fun (k, D) => (k, D ++ [d])
def typeOf (env : List V) (y : String) : G String := match (env.find? (·.n == y)).bind (·.ty) with | some t => pure t | none => throw s!"the type of `{y}` is not known"
/-- `return e` inside: the value gets a name first -/
def some_ (R : String) (e : List String) (k : String → String) : String := if e == ["z__"] then k "(some z__)" else s!"let z__ : {R} := {J e}; {k "(some z__)"}"

partial def C (f R : String) (env : List V) (E : End) (inLoop : Bool) : List St → G String
  | [] => match E with
    | .top => throw "the end of the def has no value"
    | .round call o => pure (call (o.w.map (·.1)))
    | .vars o => pure (o.term "0" "none")
    | .flag o => pure (o.term "0" "none")
  | .ex e :: r => match E, r with
    | .top, [] => pure (J e)
    | _, _ => throw "a value where a statement stands"
  | .ret e :: r => if !r.isEmpty then throw "something behind `return`" else match E with
    | .top => pure (J e)
    | .round _ o => pure (some_ R e (o.term "0"))
    | .flag o => pure (some_ R e (o.term "3"))
    | .vars _ => throw "internal: `return` in `vars`"
  | .brk :: r => if !inLoop then throw "`break` outside of a loop" else if !r.isEmpty then throw "something behind `break`" else match E with
    | .round _ o => pure (o.term "0" "none")
    | .flag o => pure (o.term "1" "none")
    | _ => throw "internal: `break`"
  | .cont :: r => if !inLoop then throw "`continue` outside of a loop" else if !r.isEmpty then throw "something behind `continue`" else match E with
    | .round call o => pure (call (o.w.map (·.1)))
    | .flag o => pure (o.term "2" "none")
    | _ => throw "internal: `continue`"
  | .lt mu p ty e :: r => do
    for x in p do if env.any fun v => v.n == x && v.mu then throw s!"`{x}` is `mut` and gets hidden"
    if p.length > 1 ∧ ty.isSome then throw "a type at a pattern"
    if (dedup p).length ≠ p.length then throw "a name twice"
    let t := ty.orElse fun _ => if p.length = 1 then tyOf env e else none
    let o ← C f R (p.map (fun x => ⟨x, t, mu⟩) ++ env) E inLoop r
    pure s!"let {tup p}{match ty with | some t => " : " ++ t | none => ""} := {J e}; {o}"
  | .asg p e :: r => do
    for x in p do match env.find? (·.n == x) with | some v => if !v.mu then throw s!"`{x}` is not `mut`" | none => throw s!"`{x}` is not known"
    if (dedup p).length ≠ p.length then throw "a name twice"
    let o ← C f R env E inLoop r
    let ty := match p with | [x] => (env.find? (·.n == x)).bind (·.ty) | _ => none
    pure s!"let {tup p}{match ty with | some t => " : " ++ t | none => ""} := {J e}; {o}"
  | .ite c a b :: r => do
    if r.isEmpty then
      if (match E with | .top => a.isEmpty || b.isEmpty | _ => false) then throw "the end of the def has no value"
      pure s!"if {J c} then ({← C f R env E inLoop a}) else ({← C f R env E inLoop b})"
    else
      if never a && never b then throw "something behind an `if` that always leaves"
      let lv := leaves false a || leaves false b
      if lv && never a && b.isEmpty then pure s!"if {J c} then ({← C f R env E inLoop a}) else ({← C f R env E inLoop r})"
      else if lv && never b && a.isEmpty then pure s!"if {J c} then ({← C f R env E inLoop r}) else ({← C f R env E inLoop b})"
      else
        let w ← (dedup (chg [] a ++ chg [] b)).mapM fun y => do pure (y, ← typeOf env y)
        let k ← fresh; let o : Out := ⟨k, f, lv, if rets a || rets b then some R else none, w⟩; let F := if lv then End.flag o else .vars o
        let t := s!"if {J c} then ({← C f R env F inLoop a}) else ({← C f R env F inLoop b})"
        let run ← if o.names.length < 2 then pure t else do   -- a def of its own, with everything that it reads
          let ps := dedup ((env.filter fun v => (c.map base ++ (words a ++ words b).map base ++ w.map (·.1)).contains v.n).map (·.n))
          let hd ← ps.mapM fun y => do pure s!" ({y} : {← typeOf env y})"
          emit s!"{o.st}def j{k}__{f}{String.join hd} : {o.rt} := {t}\n"; pure s!"j{k}__{f} {" ".intercalate ps}"
        let rest ← C f R env E inLoop r
        if !lv then pure (o.open_ run fun _ _ => rest) else
        let env' := (⟨"z__", some R, false⟩ : V) :: env
        let br ← if inLoop then C f R env E inLoop [.brk] else pure ""
        let co ← if inLoop then C f R env E inLoop [.cont] else pure ""
        let re ← if o.r.isSome then C f R env' E inLoop [.ret ["z__"]] else pure ""
        pure (o.open_ run fun g q =>
          let t := if inLoop then s!"if {g} == 1 then ({br}) else (if {g} == 2 then ({co}) else ({rest}))" else rest
          if o.r.isSome then s!"match {q} with | some z__ => ({re}) | none => ({t})" else t)
  | .for_ x it b :: r => do
    if env.any fun v => v.n == x && v.mu then throw s!"`{x}` is `mut` and gets hidden"
    let ch := chg [x] b; let st := dedup ((env.map (·.n)).reverse.filter ch.contains ++ ch)   -- in the order of their `let mut`, as Lean's `forIn` has them
    for y in st do match env.find? (·.n == y) with | some v => if !v.mu then throw s!"`{y}` is not `mut`" | none => throw s!"`{y}` is not known"
    let k ← fresh; let l := s!"l{k}__{f}"; let i := if x == "_" then s!"i{k}__" else x
    let (xt, xv, a, e) ← (match it with
      | .range a e => pure (("Nat" : String), (none : Option String), J a, J e)
      | .arr v => match env.find? (·.n == v) with
        | some ⟨_, some t, _⟩ => if t.startsWith "Array " then (if st.contains v then throw s!"the loop changes `{v}`, over which it runs" else pure ((t.drop 6).toString, some v, "0", s!"{v}.size")) else throw s!"`{v}` is no array"
        | _ => throw s!"the type of `{v}` is not known")
    let hid := binds b
    let ii := if xv.isSome || hid.contains i then s!"i{k}__" else i
    let al (y : String) := if hid.contains y then s!"{y}__{k}" else y
    let use := (words b).map base ++ (match it with | .arr v => [v] | _ => [])
    let ps := dedup ((env.filter fun v => v.n != x && use.contains v.n && !st.contains v.n).map (·.n))
    let o : Out := ⟨k, f, false, if rets b then some R else none, ← st.mapM fun y => do pure (y, ← typeOf env y)⟩
    let ts := (← ps.mapM (typeOf env)) ++ o.w.map (·.2)
    let call (w : List String) := " ".intercalate ([l, "n__", s!"({ii} + 1)"] ++ ps.map al ++ w)
    let env' := (if x == "_" then [] else [(⟨i, some xt, false⟩ : V)]) ++ env
    let body ← C f R env' (.round call o) true b
    let body := match xv with | some v => s!"let {i} : {xt} := {v}[{ii}]!; {body}" | none => body
    let body := if xv.isNone && ii ≠ i then s!"let {i} : Nat := {ii}; {body}" else body
    let body := String.join ((← (ps.filter hid.contains).mapM fun y => do pure s!"let {y} : {← typeOf env y} := {al y}; ")) ++ body
    let sep (l : List String) := String.join (l.map fun y => ", " ++ y)
    emit (o.st ++ s!"def {l} : Nat → Nat{String.join (ts.map fun t => " → " ++ t)} → {o.rt}\n  | 0, _{sep (ps.map fun _ => "_")}{sep st} => {o.term "0" "none"}\n  | n__ + 1, {ii}{sep (ps.map al)}{sep st} => {body}\n")
    let rest ← C f R env E inLoop r
    let re ← if o.r.isSome then C f R ((⟨"z__", some R, false⟩ : V) :: env) E inLoop [.ret ["z__"]] else pure ""
    pure (s!"let a{k}__ : Nat := {a}; let e{k}__ : Nat := {e}; " ++
      o.open_ (" ".intercalate ([l, s!"(e{k}__ - a{k}__)", s!"a{k}__"] ++ ps ++ st)) fun _ q => if o.r.isSome then s!"match {q} with | some z__ => ({re}) | none => ({rest})" else rest)

/-- the binders `(a b : T) ..` -/
partial def binders (ts : List Tok) (o : List V) : M (List V × List Tok) := match ts with
  | t :: r => if t.s ≠ "(" then pure (o, ts) else do
      let (ns, r) ← upto ":" 0 r []; let (ty, r) ← upto ")" 0 r []; if !ns.all isName then throw "a binder"
      binders r (o ++ ns.map fun n => ⟨n, some (J ty), false⟩)
  | [] => throw "a def ends"
/-- a text: every def with `:= Id.run do` rewritten, the other ones as they are -/
def text (src : String) : M String := do
  let parts := ("\n" ++ src).splitOn "\ndef "; let mut o := parts.headD ""
  for p in parts.drop 1 do
    if (p.splitOn "Id.run do").length == 1 then o := o ++ "\ndef " ++ p else
    let ts ← lex ("def " ++ p).toList 0 true []
    let _ :: f :: r := ts | throw "a def"
    let (ps, r) ← binders r []
    let c :: r := r | throw "a def"
    if c.s ≠ ":" then throw "a def without its type"
    let (R, r) ← upto ":=" 0 r []
    let a :: b :: r := r | throw "a def"
    if a.s ≠ "Id.run" || b.s ≠ "do" then throw "`Id.run do` at another place"
    let (B, r) ← block 0 r
    if let t :: _ := r then throw s!"left over: `{t.s}`"
    let (t, (_, D)) ← (C f.s (J R) ps.reverse .top false B).run (0, [])
    o := o ++ "\n" ++ String.join D ++ s!"def {f.s} {" ".intercalate (ps.map fun v => s!"({v.n} : {v.ty.getD ""})")} : {J R} := {t}\n"
  pure o
def main (a : List String) : IO Unit := do
  for f in a do match text (← IO.FS.readFile f) with
    | .ok t => IO.println s!"=== {f}\n{t}"
    | .error e => IO.println s!"=== {f}\nREFUSED {e}"
