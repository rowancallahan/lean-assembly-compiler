# FE_FUEL: more spellings of the fuel loop (FEATURE_BLOCKERS row 14)

Branch keep_round1_fefuel, base keep_round1_final-green @ 52b8f82f.

## What landed

The fuel loop nano accepts is still exactly one form in the parser (`ParSpec.pDef`):

    def f : Nat → T… → R
      | 0, a, b => Z
      | n + 1, a, b => S

Two more spellings are now turned into that form by the desugarer (stage t10), before the parser. Parser, code generators and all back ends
are untouched.

1. **Several wildcards in a clause.** Between a clause's `|` and its `=>`, the j-th `_` becomes a fresh name made of j+2 dollar signs
   (`$$`, `$$$`, …). A source name cannot contain `$`, and the `match` desugarer's own name is one `$`, so the names are fresh and distinct.
   Before: one `_` per clause was accepted, two were rejected (duplicate binder). `_ + 1` as the fuel pattern also works (the body then cannot
   use the fuel, as in Lean).
2. **Step clause first.** `| n + 1, … => S` then `| 0, … => Z`: the two clauses are exchanged. Trigger: the first `|` after an `→` is
   followed by an identifier. Lean gives both orders the same meaning because the two patterns `0` and `n + 1` do not overlap.

Not a way to accept texts Lean rejects: after the rewrite the text still has to pass the unchanged parser, which wants exactly `0` then
`id + 1`. A `_` outside a pattern list, `_` for the zero literal, one clause, three clauses, two zero or two step clauses are all still
rejected (probes below).

## Where

* Spec (trusted, not under Spec/): `Nano/Lexer/DsSpec.lean`. Old `ds` is now `dsM`; new `ds = dsM, then dsS (swap), then dsW (wild)`.
  Both new steps have a "nothing to do" scan first (`noSwap`, `noWild`) and then return the input itself. Recorded in Testing/TRUST.md.
* Compiler source: `Nano/Lexer/Dsg.lean`: old `t10` is `t30`; new t31..t38; `t10 = t34 (t38 (t30 t))`. 9 new defs (381 → 390).
* Proofs: `DsSound.lean` (`t30_sound`, body unchanged), new `SwapSound.lean` (`t38_sound`), new `WildSound.lean` (`t34_sound`, and
  `t10_sound` with the statement it had before), `DsTok.lean` (the output is still a well-formed token list; `ds_id` now also needs
  `noSwap`/`noWild`, which hold for the compiler's own source by `decide +kernel` in `Main/SelfC.lean` and `Expr/SelfSrc.lean`).
* Self-host inputs regenerated (B2/B3, GA_arm.bin, Cert, SrcLink, CData, LeanC, generated.sha256). `Tests/SelfInQuiet`, `SelfInPath`:
  def indices shifted by 9, and path lemmas for the four new defs the compiler's own run goes through.

## Tests (against real Lean)

`Testing/nano/v2self/fuzz/widen_probe.py`: 20 new "fuel:" probes; each is elaborated by Lean and compiled by nano (RISC-V and ARM), verdict
and output compared. Result: 99 probes, 0 FAIL, 7 narrow (Lean accepts, nano rejects). Two of the narrow ones are new probes: a `match`
that is the whole body of a clause followed by another clause (nano ends a match at the next `|`; as before this change).

## Not done (row 14 rest), and why

| spelling | why not here |
|---|---|
| `def f (n : Nat) (a : T) : R := match n with \| 0 => .. \| k + 1 => ..` | token rewrite of binders into an arrow type plus renaming; needs a "name not used" scan and its proof. Fits as another step before `dsM`, gated on `noMatch`. Largest remaining FE item. |
| `Nat.succ k`, `.succ k`, `Nat.zero`, `.zero` | the lexer rejects `.`; needs Lex2Spec/Lex2/Lex2Sound first |
| `(n)`, `(n + 1)`, `(0)` in patterns; `(Nat) →`, `(n : Nat) →` in the type | not safe as a context-free token rewrite (it would also accept texts Lean rejects); belongs in ParSpec/Par1 |
| fuel parameter not first | the recogniser and the loop code generator fix fuel = first parameter; parser + codegen change |
| a `match` as a whole clause body before the next clause | match-end rule in `dsM` (the FE-MATCH session's area) |
| fuel expressions at call sites: `f (len' x + 1)`, `f (len' x * 2)`, `f x.length`, `f (len x).toNat` | **stopped.** The fuel argument is a literal or a plain `Nat` name today. An expression needs `Nat` arithmetic in the expression semantics with a bound (a `Nat` has no size limit, the machine word does), i.e. a change to the trusted Sem/ExprSpec and the bridge. Not a desugarer job; needs an owner decision. `x.length` also needs the lexer `.`. |

## Checks

See the commit message / the report to the parent session for the gate results of the final sha.
