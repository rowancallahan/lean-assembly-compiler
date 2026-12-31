# Small forms that every Lean file has: `abbrev`, `/-- .. -/` in front of a field, `deriving`, names with dots, equations by number

2026-12-31. Rules and a prototype (`forms.py` for 1 to 3 `names.py` for 4, `numbers_.py` for 5, in `Testing/nano/funs`); the compiler is not changed. Gaps 6, 7, 12 and half of 11 of `login/gaps/AES_GAPS.md` (branch `keep_round1_aes`). All statements about Lean were tried with Lean 4.35.0-rc3.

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

## 5. Equations by number: `| 0 => A | 1 => B | j + 2 => .. f (j + 1) ..`
Gap 11, prototype `numbers_.py`. It becomes

    | 0, a => A
    | n + 1, a => if n == 0 then B else .. f n ..

* `j + 1` is the counter `n` itself, so the recursion has nano's form and no arithmetic is needed. This is all that lean-aes' `rconByte` uses. The stage works for any `j + k`, the equations in any order, and numbers in front of `n + 1`.
* The equations may use different names; they all get common new ones.
* **Refused, as in Lean:** a number without an equation; an equation that can never be reached (a number twice, or behind a `+` that takes it).
* **Refused, though Lean accepts it:** `j` itself, or `j + 3` where the counter is `j + 1`: this needs `-` and `+` on `Nat` (ATTACKS builds them); a call two steps down (`f j`); patterns that are no names in the other columns; two equations with `+`; `| 0 | 1 => ..`.
* A def with one `Nat` and nothing else (`rconByte : Nat → Byte`) is still refused by nano's own head rule. The other half of gap 11.

**Tested, not proved:** `numberstest.py`, random equations and `numbers.txt`: 630 programs in three runs, 301 accepted, **0 wrong**, 226 refused by both, 103 refused only here. 7 planted mistakes found; the rule about a `match` inside is not planted (without it nano refuses the result).

## 6. All stages in one chain
`chain.py CHECK W [N] [SEED]`: names → forms → numbers → functions and operators → nano's rules with LISTS' `SmlSpec`, on programs that mix all forms with `let (a, b, c)`, named arrows, `min`, `max` and comparisons in a `let`; a third of the programs has one word broken. CHECK is `numrule/check.lean`, built with `Testing/nano/arrays/small.patch`. Rules only, no machine code.

**What only the chain showed** (each stage was right alone):
* **A def that nobody calls.** The function stage wrote only what `m` needs, so a mistake in an unused def was gone, and we accepted what Lean refuses (9 of 700). Now every def is written, and one that takes functions and is never called gets a copy with stand-ins, only so that nano checks it.
* `instance :` right behind a structure was read as a field with the name `instance`.
* A parameter `Word.sum` (a name with a dot) became a good name in the names stage.

**The order.** The function stage must stand behind names and comments: in front of them it drops what they have to refuse (wrong accepts in the runs). Behind the numbers it takes twice as many programs as in front. The others may be exchanged; numbers first took one or two programs more, never a wrong one.

**Two large runs** of 1,500 programs: seed 11: 500 taken, 0 wrong. Seed 12: 480 taken, **2 wrong**, both from two `/--` comments in a row in front of a def: the function stage dropped them before nano saw them. The comment stage refuses them now; checked on these two programs, the large runs were not repeated. In the compiler the lexer comes first and refuses this already.

## 7. Next step: the compiler (not begun; stopped on 2026-12-31 because of the usage limit)
**There is only the rule for `deriving`, `Nano/Lexer/FrmSpec.lean`; nothing calls it, there is no code and no proof.** Put in `DsSpec.dsM` right behind the frame (in a copy), it was tested against Lean with `derive.py`: 3,000 programs, 1,756 with `deriving` taken, 0 wrong. A rule that does not check the inner types is found (16 wrong of 600). Without `deriving` nearly all programs that are refused only here are refused as well.

To do, in this order: (1) its code in `Dsg.lean`, defs from `t700` on (LISTS uses `t449` and up), called around the frame's result, inside the argument of `t352`; the proof that the code meets `FrmSpec.frm`, `frm_tokWF` (whole tokens), and `frm ts = some ts` for a text without `deriving`, which the compiler's own source needs; `why`. (2) Comments in front of fields: `declNext` in `Lex2Spec` and the field column in `LaySpec`. (3) `abbrev`. Then names, operators, functions, numbers. Merge LISTS' next sha first (e82e9bbe4 or later). LISTS measured that each stage that walks over the whole text costs about 1 % of the compile time: ask once, in front of all these stages, whether there is something for them. Operators and `x.f` need types: ask LISTS before touching `TypSpec`.

## Not in any of these stages
Not run: ARM, `UInt8` as a type. On a real file (lean-aes' `Basic.lean`) only `names.py` and `forms.py` were run one after the other.
