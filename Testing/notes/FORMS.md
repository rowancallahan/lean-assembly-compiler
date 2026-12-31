# Three small forms that every Lean file has: `abbrev`, `/-- .. -/` in front of a field, `deriving`

2026-12-31. Rules and a prototype (`Testing/nano/funs/forms.py`); the compiler is not changed. Gaps 6 and 7 of `login/gaps/AES_GAPS.md` (branch `keep_round1_aes`). All statements about Lean were tried with Lean 4.35.0-rc3.

All three only take text away or replace a name. nano's own rules (layout, names, types) still judge the result.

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

## Tested
`formstest.py OUTDIR [N] [SEED]`: random programs, two thirds with something in a wrong or odd place, and `forms.txt` by hand. What the stage and nano accept, Lean must accept, and Lean on the user's text, Lean on ours and the RISC-V machine code must give the same. Two runs, 687 programs: 273 accepted, **0 wrong**, 285 refused by both, 129 refused only here (75 for `abbrev` not in column 0; 45 for a `|` further left than the one before, which is nano's rule today). Eight planted mistakes are found. The rule about `end` has no plant: nano takes a namespace only around the whole program and refuses those programs anyway.
**Not proved:** nothing here is. **Not run:** ARM; `UInt8` as a type (not in this branch's compiler; the tests use `UInt64`).
