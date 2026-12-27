# Loops: `match` on the counter

New in the compiler:

    def f (n : Nat) (a s : UInt64) : UInt64 :=
      match n with | 0 => s | k + 1 => f k (a + 1) (s + a)

It is rewritten to the clause form (`def f : Nat → UInt64 → UInt64 → UInt64 | 0, a, s => s | k + 1, a, s => …`), the only one the parser reads.
Lean gives both the same meaning; the term check compares the two. The step arm may come first. `fun n a => match n with …` works too.

## Rules

* The counter is the first parameter and the `match` is the whole body: no `let` before it, no parentheses around it.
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
## Not done: the counter at any place

`def f (a : UInt64) (n : Nat) …` and `| a, 0 => …` are refused. A prototype of the specification exists (`counter.patch` in commit c2fbc58e; 5,000 programs, 0 wrong).
The proof touches about 25 files that say "the counter is the first parameter": 12 of the parser, 5 in `Nano/Expr`, 11 in `bridge/`.
`Nat` as an ordinary type changes the same files, so both are to be done together.
