# Loops: `match` on the counter

New in the compiler:

    def f (n : Nat) (a s : UInt64) : UInt64 :=
      match n with | 0 => s | k + 1 => f k (a + 1) (s + a)

It is rewritten to the clause form (`def f : Nat → UInt64 → UInt64 → UInt64 | 0, a, s => s | k + 1, a, s => …`), the only one the parser reads.
Lean gives both the same meaning; the term check compares the two. The step arm may come first. `fun n a => match n with …` works too.

## Rules

* The `match` is the whole body: no `let` before it, no parentheses around it. The counter may be any parameter (last section).
* The predecessor `k` is what it was before: the counter of the self-call, not a number.
* The name `n` may not stand in an arm (there it means the whole counter, which nano has no word for), unless `k` is called `n` too.
* A `match` without parentheses as the end of the first arm is refused, as in the clause form: write `| 0 => (match a with …)`.

## Where

| | |
|---|---|
| specification (trusted, 106 lines) | `Nano/Lexer/CtrSpec.lean`; `DsSpec.ctrDs` puts it between the definition forms and the pipeline |
| code | `t140`–`t153` in `Nano/Lexer/Dsg.lean`; `B2.bin` grows by 13,368 bytes to 594,124 |
| proof | `Nano/Lexer/CtrSound.lean`: `t152_sound`: what the code gives is what the specification says. `DsTok.lean`: the output is a whole token list |

A text without `match` skips the stage; the compiler's own source is one.

## Tests against Lean

| | |
|---|---|
| `fuzz/fun_probe.py` | 50 texts for this form; the 37 marked `-` nano must refuse whatever Lean says: predecessor as a number, `n` in an arm, `match` on something else, name taken by another parameter, arms too few, too many or of another shape |
| `numrule/grid.py` | 3 new places (zero arm, step arm, both arms) in all combinations: 12,138 programs, 4,459 accepted, 0 wrong accepts |
| `counter/ctr_fuzz.py` | random loops, verdict and values; a step of `numrule/run.sh` with a planted mistake (`occ`); its programs are also in the term check |

The self-test of the term check (`SABOTAGE=1`) says "4 equal but not proved". These are 4 pairs of forms with the same meaning for which the check has no rule; it reports them as different.
They are not programs and not mistakes. The self-test now prints them:

`a` / `- -a`, `- -a` / `a`, `max a b` / `max b a`, `max b a` / `max a b`.

## The counter at any place

    def f (a : UInt64) (n : Nat) (s : UInt64) : UInt64 :=
      match n with | 0 => s | k + 1 => f (a + 1) k (s + a)

    def g : UInt64 → Nat → UInt64
      | a, 0 => a | a, k + 1 => g (a + 1) k

Inside nano the counter stays the first parameter (register, stack frame and loop code do not change). `DefI.cj` is its place in the source;
the parser moves it there and back (`ParSpec.mv`, `ParSpec.fr`), and the emitted Lean term has the parameters in the order of the source.

Rules:

* One counter per def: the parameter of type `Nat`. A second one is refused.
* If the counter is not the first parameter, its argument in a call must be a number or `len' x` (`ParSpec.cntOk`). `f a (if c then 3 else 4)` is refused:
  the numbering of the `let`s follows the order of the arguments inside, not the order of the text. This refuses valid programs. With the counter first nothing changes.
* The later binder wins when two things have one name, as in Lean.

Proof: `bridge/Bridge/Close/Loop.lean`. The loop's stored value is `fun ts => Nat.rec _ z s (the counter) (the other parameters)`;
`ins_eq` says that a function with one more parameter at place `c` is the function without it, applied at that place.
The `.zero` and `.succ` equations have `0` and `n + 1` at place `c` of the left side. For `c = 0` these are the statements from before.

Cost and tests (on batch next7, 8c5ecf9b):

| | |
|---|---|
| a loop with the counter first or second | the same machine code, byte for byte |
| compiler | 8 defs more (487), `B2.bin` 600,836 bytes (+3,076) |
| compiling the compiler's source | 1,779,099,326 instructions (+0.2 %, same source text) |
| fixpoints | RISC-V, native ARM, translated ARM, x86-64 |
| `ctr_fuzz.py` (in `numrule/run.sh`), counter at every place, names that clash | 0 wrong accepts, 0 wrong values |
| proof tool (`Testing/trialexport`, `newforms.py`) | 207 programs, 0 bad: for each accepted one the kernel checks that nano's term is Lean's function |

Together with structures (`keep_round1_struct1b` @ 58a7f6d2, trial merge, not pushed): only generated files, the lexer README and `bridge/lakefile.toml` conflict;
the merged compiler reaches its fixpoint (663,500 bytes). `names.py`: 2,535 programs, 0 wrong accepts; with the 949 new ones of `counter/names_later.patch`
(counter in a later place) also 0 wrong, but **all 663 valid ones are refused**: `TypSpec.top` and `clause` read a loop only as `Nat → …`, `| 0 , …`, `| n + 1 , …`.
A text without a structure skips that stage and is not affected. To do when both are in one base: `TypSpec.top`, `clause`, the same in `Typ.lean`, and
`TypClause`, `TypTop`, `TypSize`, `TypTok`.
