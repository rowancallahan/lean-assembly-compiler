# NANO_NARROWER: Lean-valid programs that nano (B2.bin) rejects

Branch `keep_round1_narrow` (from `keep_round1_final-green`). Compiler: `Testing/nano/v2self/B2.bin`, run with `nanorun`
(`run/nanorun.c`, built with `cc -O2`) because the session has no `qemu-riscv64`. Compile result: non-empty code = accepted, empty = rejected.
Lean: 4.35.0-rc3 via elan. A probe is "Lean-valid" when `Nano/Main/Prelude.lean` + the program elaborate with no error.
Nano gives no diagnostics, so each class below comes from a probe built to isolate one construct; the minimal repro was run on its own.
Not checked: that the Lean value equals what nano computes when it accepts (this note only measures rejection).

Tools (new, `Testing/nano/narrow/`, unproven glue):
`probe.py OUTDIR` runs ~430 hand-written probes through nano and Lean and writes `rows.json`; `classify.py rows.json` buckets them;
`xform.py OUTDIR SEED` applies Lean-preserving rewrites to programs nano accepts (8 examples + 13 accepted `nanogen` programs) and counts rejects.
Run: `PATH=$HOME/.elan/bin:<dir with nanorun>:$PATH python3 Testing/nano/narrow/probe.py /tmp/o`.

## Premise check
`7 + (b <<< 3)` (b : UInt64) is **not** Lean-valid here: with Lean 4.35.0-rc3 `def g (a b c : UInt64) : UInt64 := 7 + (b <<< 3)` fails with
`failed to synthesize HAdd Nat UInt64`, as do `7 + (b >>> 3)`, `7 + b <<< 3`, `1 <<< 3`, `(1 <<< 3) + a`. nano rejects all of them (consistent).
What nano rejects while Lean accepts is the same expression with an ascription: `(7 : UInt64) + (b <<< 3)` and `7 + (b <<< (3 : UInt64))`
(class 2). `(b <<< 3) + 7`, `1 + (a &&& b)`, `7 + (a ||| b)`, `a <<< 3 + 1` are accepted by both.

## Counts
probe.py: 432 probes: nano accepts 307 (all Lean-valid); nano rejects 125, of which 107 are Lean-valid (the classes below) and 18 Lean rejects too.
xform.py (rewrite classes over 21 accepted programs; "one" = one random site, 3 per program):

| rewrite | nano rejects (Lean-valid) |
|---|---|
| numeral -> hex (`0x10`) | 20/20 all-sites, 60/60 one-site |
| numeral -> `(n : UInt64)` | 20/20 all (Lean errors in Nat fuel slots), 48/60 one-site rejected and Lean-valid, 12 Lean errors |
| `let v := e; body` -> newline | 11/11 programs with lets, 33/33 one-site |
| `\n` -> `\r\n` | 21/21 |
| `1000` -> `1_000` (programs with a numeral >= 1000) | 5/20 all, 1/60 one-site (accepted otherwise) |
| parenthesize one atom/numeral on a RHS | 11/63 one-site: all rejects are the fuel argument `(n)` or the callee `(f)`; 20/21 all-sites |
| `(if ...)` operand -> unparenthesized `op if ...` | 1 one-site Lean-valid reject; rest Lean errors from changed typing (probe 71, 343 are the clean repros) |
| rename all identifiers (suffix, `v_` prefix, UPPERCASE) | 0/63 rejects |
| layout: blank lines, indent 1/4, trailing spaces, comments, `then`/`else` on new lines, leading zeros `007`, no final newline, tight `a+b`, `:=` newline | 0 rejects (all variants accepted) |

(`paren_rhs` and most `paren_if` variants are Lean errors or no-ops from my rewriter; ignore them.)

## Classes (probe.py, Lean-valid and nano-rejected), with a minimal repro each
Probe numbers refer to `rows.json` order of `probe.py`. `g` = `def g (a b c : UInt64) : UInt64 := E`.

| # | class | n | minimal repro | suggested change | effort |
|---|---|---|---|---|---|
| 1 | shift amount not a numeral | 5 | `a <<< b`, `a >>> (b)`, `a <<< (3)`, `a <<< (1 + 2)` | accept a general UInt64 shift operand: needs new codegen (variable shift, mod 64 semantics as in Lean) plus semantics, proof | L (new op in Sem + codegen RV/ARM + proofs). A parenthesized/constant-folded literal only: S |
| 2 | numeral ascription | 5 | `(5 : UInt64)`, `a + (5 : UInt64)`, `(7 : UInt64) + (b <<< 3)` | parser: accept `( numeral : UInt64 )` as a UInt64-typed numeral; feeds NumSpec as a UInt64 anchor | S-M (ParSpec + NumSpec + parser stage; NumP proofs touched) |
| 3 | hex / binary / `_` numerals, numerals >= 2^64 | 12 | `a + 0xFF`, `0b101 + a`, `1_000 + a`, `f 0x10 ...`, `18446744073709551616 + a` | lexer: convert to the same numeral token (value mod 2^64 for UInt64; keep Nat fuel exact). >= 2^64 wraps in Lean for UInt64 but is a Nat elsewhere, so reject that deliberately | S (Lex2Spec + lexer stage + lex proof); hex is by far the most useful |
| 4 | comparison / boolean operators | 9 | `if a != 1 then b else c`, `a > 1`, `a <= 1`, `a >= 1`, `a == 1 && b == 2`, `a == 1 \|\| b == 2`, `!(a == 1)`, `a < b ∧ b < c`, `(a < b) = true` | desugar in DsSpec: `a > b` = `b < a`, `a != b` = `if a == b then else`-swap, `<=`/`>=` = swapped `if`, `&&`/`||` = nested ifs | M (new Ds rules + DsSound); `>`, `!=` are S |
| 5 | parenthesized condition | 2 | `if (a == 1) then b else c` | parser: allow `( cond )` as the condition (already noted as rejected in fuzz README) | S |
| 6 | `if` as operand without parens | 2 | `a + if a == 1 then b else c` | parser: allow `if`/`let` as the right operand of a binary operator (regress_operand_if.txt deliberately rejects it: ParSpec operands are pBin) | M (ParSpec + ParInv proofs; weigh against the deliberate rule) |
| 7 | `let` forms | 9 | newline-separated `let v := a + 1⏎  v + b`; `(let v := a; v) + 1`; `a + (let v := b; v)`; `let v : UInt64 := a; v`; `have v := a; v` | newline as the `;` separator is layout-sensitive; operand `let` is the same issue as 6; type ascription on let needs the NumSpec anchor from 2 | newline: M (the lexer must emit a separator by column: Lex2Spec + ParSpec); operand let: M; `: UInt64`: S after 2 |
| 8 | dotted / unicode identifiers | 2 | `def x.y ...`, `def αβ ...` (all ASCII names, any length, UPPERCASE, `v_`, `x'` accepted) | lexer identifier class | S-M; low value |
| 9 | `fun`, pattern lambda, `do`, pipeline | 9 | `def g : UInt64 → UInt64 → UInt64 → UInt64 := fun a b c => a + b`; `w <\| g ...`; `w $ g ...`; `g ... \|> w` | `<\|`, `$`, `\|>` as Ds sugar to application; `fun` defs: Ds | `<\|`/`$`/`\|>`: S-M in Ds; `fun`/pattern-lambda defs: M; `do`: out of scope |
| 10 | attributes, modifiers, commands | 13 | `@[simp] def`, `@[specialize]`, `partial def`, `open List in`, `section ... end`, `#eval`, `example`, `termination_by n => n` after the fuel loop, a trailing extra `def` after `m`, `set_option .. in`, `namespace N` + qualified call | trivia skipper (DsSpec already skips `@[inline]`, `private`, doc comments, comments): extend its whitelist; commands that do not define things (`#eval`, `example`, `open`, `section`) skip; `namespace` + qualified names needs name resolution (L) | trivia: S each; `termination_by`: S; later defs after `m`: depends on the "entry is last" rule (S, but it is part of the spec); namespaces: L |
| 11 | shape of `m` | 4 | `def m (x : List UInt8) : List UInt8 := x`; `if len x == 0 then [] else x`; `f (len' x) x 0 ([] : List UInt8)` | input `x` as a list value is an ownership issue (fuzz README lists it); `([] : List UInt8)` is S (ascription on `[]`) | `x` as value: L (ownership model); `[] : T`: S |
| 12 | fuel-loop shape | 16 | `match n with \| 0 => a \| n + 1 => f n ...` (def with params, not the `Nat → ...` equation form); `\| Nat.succ n`; `\| .zero`/`.succ n`; `\| Nat.zero`; `\| 0, _, _, a` (wildcards in the fuel clause); `\| (n + 1)`; clause order `n + 1` before `0`; fuel not first; `(Nat) →`; named binder `(n : Nat) →`; `(f) n x ..`; `f (n) x ..` | the loop recognizer (own stage) works on the exact `\| 0, ... \| n + 1, ...` shape. Accept the `match n with` desugaring and the listed equivalent spellings in Ds before the recognizer (wildcards, `Nat.succ`, `(n + 1)`, order); parenthesized `(n)`/`(f)`: parser | `match n with` form: M; wildcard/order/paren spellings: S each; fuel param not first: M (recognizer + ownership) |
| 13 | fuel expression | 6 | `f (len' x + 1) ..`, `f (len' x * 2) ..`, `f (len x).toNat ..`, `f x.length ..` | already documented as rejected (examples/README); `len' x + k` is a different bound, so needs a bounds argument | M (fuel is the termination/room argument) |
| 14 | `match` forms | 12 | multi-scrutinee `match a, b with \| 0, 0 => ..`; or-patterns `\| 0 \| 1 =>`; hex pattern `\| 0x10`; `match h : a`; match as operand `1 + match ..`, `(match ..) + 1`, `let v := match ...`, nested match in an arm without parens; `match (a)`, `\| (0) =>`; tuple scrutinee | DsSpec already desugars single-scrutinee literal `match` at statement position; extend to or-patterns (S), parens (S), multi-scrutinee (M, nested ifs), operand position (= class 6/7) | S-M each |
| 15 | CRLF line endings | 1 (21/21 in xform) | any program with `\r\n` | lexer: treat `\r` as whitespace/newline | S |

Lean-invalid but nano-rejected (both reject, 18 probes): `7 + (b <<< 3)` (above), `y.z` param, `protected def`, non-exhaustive literal match, `let v := a; v := 3`, etc.

## What nano accepts that the docs say it does not
`^^^` is accepted (both examples/README and fuzz README say the lexer rejects it): `def g .. := a ^^^ b` compiled; `/` and `%` accepted;
multi-letter, `_`, `'`, UPPERCASE names for defs, params, lets and the input of `m` (README: "one lowercase letter"); `@[inline]`, `private`, doc comments,
line-wrapped applications and signatures, any indentation, no final newline, tight `a+b`, `(a)` anywhere except the fuel argument and callee, `((i + 1))`, `rd (x) i`.
Bare accumulators in self calls (`f n x i a`) are accepted here too (README says ownership rejects them).

## Suggested order (value / effort)
1. hex numerals, `_` separators, CRLF, `(n : UInt64)`: lexer/parser only (S each). Hex is the most likely to appear in real programs.
2. `>`, `!=`, `<=`, `>=`, `&&`, `||`, parenthesized condition: Ds rewrite to existing `==`/`<`/nested `if` (S-M, one proof pattern).
3. `match n with` / `Nat.succ` / wildcard spellings of the fuel loop: Ds in front of the recognizer (M).
4. newline-separated `let`, operand `if`/`let`/`match` (M, layout and ParSpec; operand-if was a deliberate rejection, see regress_operand_if.txt).
5. variable shift amounts (L), `x` as a list value (L), namespaces (L): leave.
Effort labels are guesses from the file layout (`Nano/Lexer/*Spec`, `Nano/Parser/ParSpec*`, `NumSpec`, `DsSpec` are trusted specs with stage code and soundness proofs behind them); none was prototyped. Any change also changes B2.bin and its fixpoint.
