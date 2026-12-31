# Small forms that every Lean file has: `abbrev`, `/-- .. -/` in front of a field, `deriving`, and names with dots

2026-12-31. Rules and a prototype (`forms.py` for 1 to 3 and `names.py` for 4, in `Testing/nano/funs`); the compiler is not changed. Gaps 6, 7 and 12 of `login/gaps/AES_GAPS.md` (branch `keep_round1_aes`). All statements about Lean were tried with Lean 4.35.0-rc3.

They only take text away, replace a name, or turn `x.f a` into a call. nano's own rules (layout, names, types) still judge the result.

## 1. `abbrev Byte := UInt8`
* Behind its declaration the name counts as the type, where a type stands. A name for a name, for a list and for a pair work too.
* **Refused:** the name used before its declaration or behind the `end` of its namespace; the same name for a parameter, field, `let` or def. Lean takes the nearer one: after `(Byte : UInt64)`, `(x : Byte)` is an error.
* `abbrev k : UInt64 := 3` and `abbrev f (x : ..) := ..` are no types: write `def`.
* A second name of a structure does not open its functions: `V.mk` and `V.f` do not exist for `abbrev V := W`. `v.f` means `W.f`, also if there is a `V.f`.

## 2. `/-- .. -/`
* In front of one field `name : type`, or of a constructor (before or behind its `|`, not both). **The comment counts as the start of the field**: its column must be that of the other fields.
* Refused, as in Lean: two in a row; in front of `deriving`, `where`, `end`, a parameter, an arm; at the end of the structure, unless a definition follows, to which it then belongs. Two names `a b : T` behind one comment are refused too.
* Where it ends is not obvious: `/-- a --/` has no end, but `/- a --/` has one; in `/-- -- -/` the rest of the line is a comment inside of the comment. nano has the right rule for this (`docWs` in `Lex2Spec.lean`), and the new stage must use that one. My first version had its own, and the test found it.

## 3. `deriving`
* Left out behind a structure or an enum with fields: `DecidableEq BEq Repr Inhabited Hashable Ord Nonempty`. Every other class is refused with its name.
* **Lean refuses `deriving C` if a structure inside has no `C`**, so the stage checks that, also through a second name. `DecidableEq` inside serves for `BEq`, `Inhabited` for `Nonempty`.
* An enum's `BEq`, `DecidableEq`, `Repr`, `Inhabited` stay: nano reads them, and needs them for `==`.
* `==` on a structure is refused by nano as before: a wish for later. `deriving instance` is refused.

## Tested, 1 to 3
`formstest.py OUTDIR [N] [SEED]`: random programs, two thirds with something in a wrong or odd place, and `forms.txt` by hand. What the stage and nano accept, Lean must accept, and Lean on the user's text, Lean on ours and the RISC-V machine code must give the same. Two runs, 687 programs: 273 accepted, **0 wrong**, 285 refused by both, 129 refused only here (75 for `abbrev` not in column 0; 45 for a `|` further left than the one before, which is nano's rule today). Eight planted mistakes are found. The rule about `end` has no plant: nano takes a namespace only around the whole program and refuses those programs anyway.
**Not proved:** nothing here is. **Not run:** ARM; `UInt8` as a type (not in this branch's compiler; the tests use `UInt64`).

## 4. Names with dots, and namespaces inside of each other
`AES.Word.map` becomes one plain name. This stage runs before the other three. What a name means, as Lean decides it:

1. **A local name** (parameter, `let`, `fun`, arm) comes first. We refuse the program if a def has the same name there.
2. **Then the definition's own name**, whichever namespace completes it. In `B.W.h`, `W.h` is `h` itself, not `B.W.W.h`. My first version took the inner one, so a loop called the wrong function; a random program showed it.
3. **Then the longest name**, and for it the innermost namespace. `k.a` is an outer def `k.a`, even if an inner `k` has a field `a`.
4. `def W.f` counts as `namespace W` for its body *and its type*: there `k` means `W.k` first. For `structure W` this is not so inside of its fields.
5. A name counts only behind its declaration.
6. `end A.B` or two `end`s; `end` needs the name; a `section` must be ended before its namespace.

**`x.f a`** for a def `T.f` of the user's: `x` goes to the place of the first parameter of type `T`, not always the first. This stage knows only types that are written at a parameter or `let`. If two types have an `f` and the type is not written, it refuses and says so. If it is wrong about the type, nano's types refuse the result. In the compiler the types stage can do this without the restriction.

**Refused:** `open`, `_root_.`, theorems, names of Lean's own (`def Nat.f`), `A.k` beside `A_k` (only in the prototype: in the compiler the new names begin with `%{`), `x.f` as a function if `x` is not its first argument.

**Tested, not proved:** `namestest.py`, random programs in which few short names stand for many defs, and `names.txt`: 952 programs in four runs, 523 accepted, **0 wrong**, 363 refused by both, 66 refused only here. 5 planted mistakes found; four other rules are not planted, since nano's types refuse a wrong result anyway (listed in the file). lean-aes: its cipher (66 lines) without namespaces gives the same values in Lean on 3 inputs; `Basic.lean` without its theorems goes through this stage and then through 1 to 3.
