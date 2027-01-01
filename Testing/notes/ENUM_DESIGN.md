# Enums in nano: design (nothing built yet)

Every statement about Lean below was tried with Lean 4.35.0-rc3 on 2026-12-27.

## What is accepted

    inductive Color where          -- `where` may be missing; doc comments allowed
      | red | green | blue
      deriving DecidableEq         -- optional: DecidableEq, BEq or both

    match c with | .red => 1 | Color.green => 2 | .blue => 3        -- every constructor
    match c with | .red | .green => 1 | _ => 2                      -- or `_` / a name at the end

An enum is allowed as parameter, result, structure field, loop state and `let`. 1 to 62 constructors (`TypSpec.top`; 255 in the first design). No arguments, no `Type` parameters, no `open`, no `C.red` as a def's name.

## Encoding

A value is **a `UInt64`, the constructor's place in the declaration, from 0** (`c.ctorIdx`). One word: no new code in the back end, and the proofs below the types stage do not change.

* A constructor becomes `( @ ( 1 ) )`, never a plain `1`: in `let c := if a < 3 then C.red else C.green` plain numbers would be Nats.
* `match` becomes the tests nano has for number arms: `let # := c; if 0 == # then … else …`. The literal stands left, as today.
* Without `_` the last arm needs no test: it becomes the last `else`.
* **For the oracle:** `enc c = UInt64.ofNat c.ctorIdx`, inside structures field by field; then `f c = f' (enc c)`.
  For an enum RESULT: `enc (f x) = f' (enc x)`. nano's program never makes a tag that is no constructor; a tester who calls `f'` with one tests nothing.

## An enum is never a number

The types stage already gives every type a code: 1 plain, `k + 2` the declaration `k`. Enums get codes from the same table, and the same check
(`done`: the codes must be equal) refuses `c + 1`, `f 0` for a `Color`, `match c with | 0 => …`, and one enum for another. Lean refuses all four.
**The parser cannot catch an error here**, because after this stage both are `UInt64`. So the mutation test must cover it: swap types and constructors between two enums.

## Exhaustive matches

Lean refuses a missing constructor, a constructor used twice and an arm that can never match (`_` after all constructors). The types stage checks all three, because only it
knows the enum. The `match` stage before it only passes `.red` and `C.red` through as patterns, and marks a match without `_`. In a pattern, `red` without a dot is a new variable, in Lean too.

## Traps

1. **A match that Lean postpones.** `let v : UInt64 := match g (b + 1) with | .red => 1 | _ => b; if 1 < v …` is refused by Lean. That is the hole which numfix2 closes; its rule must be in the
   base before enums are built.
2. **The same without any number**, which numfix2 does not see: scrutinee `(if b < 3 then .red else C.green)`. Lean waits for the type of `.red`.
   Rule: **`.red` only where the type is known from outside** (argument, field, result, `let c : C`, operand of `==` after an enum); elsewhere `C.red`. A scrutinee is such an "elsewhere".
   This also refuses `let c := .red`, as Lean does, and some valid programs, such as `match .red with | C.red => …`.
3. **Numbers in the arms** follow the rules of today's `match`, since the text after this stage is the same. A field whose value is a `match` stays refused (`wrap`).
4. **`==`** needs `deriving BEq` or `DecidableEq`, `=` needs `DecidableEq`. The derived functions are equality of `ctorIdx`: checked for all pairs of a 2-constructor enum; the oracle can prove it per program.
   Without `deriving`, `c == d` is refused, as in Lean. I would build this last.
5. **Constructor names Lean refuses:** `rec` `recOn` `casesOn` `ctorIdx` `noConfusion` `noConfusionType` `ctorElim` `ctorElimType` `_sizeOf_1` `_sizeOf_inst`.
   Accepted by Lean, so allowed here: `mk` `ofNat` `below` `elim`.
6. **Root names** (`Bool`, …) are refused by the same table as for structures.
7. **A local named like the enum** hides it: with a parameter `C`, the type `C` is an error in Lean. nano refuses such a parameter already (`okVar`).

8. **Dots** (found by the mutants, `Testing/nano/enumnative/mut.py`). `else.red` is one name in Lean: no word character may touch the dot of `.red` (`LaySpec.dotTok`).
   After an identifier, a number or a `)` the dot needs a space before it (`h .red`; `p.x` is a field).
9. **A missing `|`** (`| red | green blue`): the dot stage drops the bars of a declaration, so it refuses a name without one.
10. **An arm too many.** The match stage writes the arms of such a match with their own words (109, 110) and not with `if` and `else`. Otherwise `| _ => 9` after all constructors would be read as the
   `else` of an `if` around the match. An inner match without parentheses is refused in every arm but a last `| _` or `| x`: in Lean it takes the arms that follow.

## State (branch `keep_round1_enumall`)

Enums: rules, nano code (types stage: `t310` to `t325`, Typ.lean; dot stage: `t346`, `t347`, Dsg.lean) and the proof that the code follows the rules, from the lexer to the types stage (`DsTop`).
The counter of `match n with | 0 => … | k + 1 => …` may not be named like an enum or a structure (`CtrSpec.isStr`): that stage drops the name before the types stage can check it.
`Bool` is such an enum, put before the text (BOOL_DESIGN.md).
`==` and `!=` on an enum need `deriving BEq` or `DecidableEq`; `=` and `≠` need `DecidableEq`. Read after `deriving`: `BEq`, `DecidableEq`, `Repr`, `Inhabited`, in any order, also in column 0 or on the next line. The enum's row has a flag for it.
Refused, though valid in Lean: other classes; `deriving` on a structure; `.red == x` (write `x == .red` or `C.red == x`); `=` or `≠` anywhere in a program with an enum that has only `BEq` (the front end does not know at `=` which type it compares);
a constructor `ofNat` or `ofNat_ctorIdx` (Lean itself refuses them with `DecidableEq`); `BEq`, `DecidableEq`, `Repr`, `Inhabited` as names of the program.
Lean names the instances `instBEqC` and so on, and a later declaration of that name is an error. The compiler refuses every declared name `inst` + capital letter (`C.j4`, NameC.lean); the rules of the types stage are laxer here. `clash.py` tests it.
The scrutinee may stand in parentheses: `match (f a) with …`. Any other scrutinee that is not a name or a call is refused; the way out is a typed `let`: `let z : C := …; match z with …`.

## Tests

Gate step `enumnative` (`Testing/nano/enumnative/run.sh`; it also runs the tests of `Bool`, `Testing/nano/boolnative`, and of `==`, `Testing/nano/enumeq`): every program goes to real Lean, to the rules, to the stages in nano code and to `B2.bin`; accepted ones run and must give Lean's values.
`cases.py`: one program per rule and trap. `names.py`: a binder whose name also means something else, in every place that binds a name. `mut.py`: random changes. `grid.py`: all combinations (below).

## Tests before code

`grid.py` gets scrutinee (parameter, call, `if`, field, constructor) x arms (all, `_`, or-pattern, variable) x place (argument, result, typed and untyped `let`, field, loop state) x later use (`<`, `==`, shift, match).
`mut.py` gets two enums that share constructor names, so that `.red` alone does not say which one is meant.
