/- Nano/Lexer/PipeSpec: the SPECIFICATION of the pipeline sugar (part of the desugaring stage `C.t10`, code `C.t30`;
used by `DsSpec.ds`), independent of its code.  Lean (Init/Notation.lean, 4.35.0-rc3):

    syntax:min term " <| " term:min : term         `f a <| x`  is  `f a x`      (right associative)
    syntax:min term atomic(" $" ws) term:min       `f a $ x`   is  `f a <| x`
    syntax:min term " |> " term:min1 : term        `x |> f a`  is  `f a x`      (left associative)

`pipe ts = some ts'`: the token words `ts` (lexer tokens 52 = `<|` or `$`, 53 = `|>`) become `ts'`, which has neither:
`f a <| x` is written `f a (x)`, the `)` where the term ends; `x |> f a` is written `f a (x)`.  The text is read once,
one record (`Fr`) per open parenthesis.  A term starts after `(`, `,`, `;`, `:=`, `=>`, `then`, `else`, `|`, `if`,
`let`, `def`, `match`, `with` and ends before `)`, `,`, `;`, `else`, `|`, `with`, `def` or at the end of the text.
Narrower than Lean on purpose (each case is rejected, never read differently):
* what is left of `<|` must be a function and its arguments (names, numbers, parenthesised terms) and nothing else:
  Lean reads `a + f <| x` as `(a + f) x`;
* what is right of `|>` must be a function and its arguments: Lean reads `x |> f + 1` as `(f + 1) x`;
* what is left of the first `|>` may also have the arithmetic operators (`a + b |> f` is `f (a + b)`), but no `==`, `<`;
* a term with `<|` has no `|>` outside parentheses and the other way round (Lean: `f <| a |> g` is `f (g a)`);
* no `==`, `<`, `if`, `let`, `match`, `:=`, `=>`, `then` or type inside the right side of `<|` or after a `|>`
  (so no pipeline in an `if` condition: Lean reads `if f <| a == b` as `if f (a == b)`). -/
import Nano.Lexer.TokSplit
namespace PipeSpec
open DsSpec (splitTok MATCH WITH)

/-- the class of a token, by its first word `k` (one row per token): 0 an atom (5 a number, 14 a name, 30 31 `[` `]`,
39-47 the prims), 1 an arithmetic operator (10 11 12 `+ - *`, 22 `^^^`, 24 25 `/ %`, 26-29 `&&& ||| <<< >>>`), 2 `(`,
3 `)`, 4 `<|` / `$`, 5 `|>`, 6 a token that ends a term and starts one (13 `;`, 15 `,`, 18 `|`, 34 `else`, 1 `def`, the
name `with`), 7 one that only starts a term (9 `:=`, 19 `=>`, 32 `if`, 2 `let`, 33 `then`, the name `match`), 8 any
other (`==`, `<`, `:`, a type) -/
def cls (a : List UInt64) : Nat :=
  let k := a.headD 0
  if k = 5 then 0
  else if k = 14 then (if a = MATCH then 7 else if a = WITH then 6 else 0)
  else if k = 6 then 2
  else if k = 7 then 3
  else if k = 52 then 4
  else if k = 53 then 5
  else if k = 30 then 0
  else if k = 31 then 0
  else if k = 39 then 0
  else if k = 40 then 0
  else if k = 41 then 0
  else if k = 42 then 0
  else if k = 43 then 0
  else if k = 44 then 0
  else if k = 45 then 0
  else if k = 46 then 0
  else if k = 47 then 0
  else if k = 10 then 1
  else if k = 11 then 1
  else if k = 12 then 1
  else if k = 22 then 1
  else if k = 24 then 1
  else if k = 25 then 1
  else if k = 26 then 1
  else if k = 27 then 1
  else if k = 28 then 1
  else if k = 29 then 1
  else if k = 13 then 6
  else if k = 15 then 6
  else if k = 18 then 6
  else if k = 34 then 6
  else if k = 1 then 6
  else if k = 9 then 7
  else if k = 19 then 7
  else if k = 32 then 7
  else if k = 2 then 7
  else if k = 33 then 7
  else 8

/-- one parenthesis level.  `st`: 0 the term is empty, 1 it is atoms only, 2 it has an operator, 3 a `|>` was just
read, 4 the function part after a `|>` is not empty, 5 the term has a token of class 8 (no pipeline here) -/
structure Fr where
  /-- the finished text of this level, before the term being read -/
  pre : List UInt64
  /-- the value piped by a `|>` (empty before the first `|>`) -/
  e : List UInt64
  /-- the term being read; after a `|>`: its function part -/
  g : List UInt64
  /-- the number of `)` owed to the `<|`s of the term -/
  c : Nat
  st : Nat

/-- the state after an atom or a parenthesised term -/
def atomSt (st : Nat) : Nat := if st = 0 then 1 else if st = 3 then 4 else st

/-- the term of a level when it ends: `e |> g` is `g (e)`; a `|>` needs a function part; the `)`s owed to `<|`s need a
non-empty right side -/
def fin (r : Fr) : Option (List UInt64) :=
  if r.st = 4 then some (r.g ++ [6] ++ r.e ++ [7])
  else if r.st = 3 then none
  else if r.c = 0 ∨ r.st = 1 ∨ r.st = 2 then some (r.e ++ r.g ++ List.replicate r.c 7)
  else none

/-- the pass: `r` the level being read, `ps` the levels around it (innermost first) -/
def go : Nat → List UInt64 → Fr → List Fr → Option (List UInt64)
  | 0, _, _, _ => none
  | _ + 1, [], r, ps => if ps = [] then (fin r).map (r.pre ++ ·) else none
  | f + 1, ts, r, ps => (splitTok ts).bind fun (a, rest) =>
    let k := cls a
    if k = 0 then go f rest { r with g := r.g ++ a, st := atomSt r.st } ps
    else if k = 1 then
      if r.st = 3 ∨ r.st = 4 then none else go f rest { r with g := r.g ++ a, st := if r.st = 5 then 5 else 2 } ps
    else if k = 2 then go f rest ⟨[], [], [], 0, 0⟩ ({ r with g := r.g ++ [6] } :: ps)
    else if k = 3 then
      match ps with
      | [] => none
      | p :: ps' => (fin r).bind fun x => go f rest { p with g := p.g ++ (r.pre ++ x ++ [7]), st := atomSt p.st } ps'
    else if k = 4 then
      if r.st = 1 then go f rest { r with g := r.g ++ [6], c := r.c + 1, st := 0 } ps else none
    else if k = 5 then
      if r.c ≠ 0 then none
      else if r.st = 1 ∨ r.st = 2 then go f rest { r with e := r.e ++ r.g, g := [], st := 3 } ps
      else if r.st = 4 then go f rest { r with e := r.g ++ [6] ++ r.e ++ [7], g := [], st := 3 } ps
      else none
    else if k = 6 then (fin r).bind fun x => go f rest ⟨r.pre ++ x ++ a, [], [], 0, 0⟩ ps
    else if r.c ≠ 0 ∨ r.st = 3 ∨ r.st = 4 then none
    else if k = 7 then go f rest ⟨r.pre ++ (r.e ++ r.g) ++ a, [], [], 0, 0⟩ ps
    else go f rest { r with g := r.g ++ a, st := 5 } ps

/-- every token is well formed and none is `<|` / `$` / `|>` -/
def noPipe : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) => a != [52] && a != [53] && noPipe f r

/-- **the pipeline sugar**: a text without `<|`, `$`, `|>` is unchanged; fewer than 2^24 words out -/
def pipe (ts : List UInt64) : Option (List UInt64) :=
  if noPipe (ts.length + 1) ts then some ts
  else (go (ts.length + 1) ts ⟨[], [], [], 0, 0⟩ []).bind fun o => if o.length < 2 ^ 24 then some o else none

end PipeSpec
