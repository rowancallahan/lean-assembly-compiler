# NAT_NATIVE: `Nat` and `Int` in nano's own front end (design)

Branch `keep_round1_natnative`, base b7e519d8, 2026-12-27, Lean 4.35.0-rc3. The compiler is unchanged. **M** = measured here, **E** = my estimate. Scripts: `Testing/natnative/`.

## Recommendation

**Replace the number rule (`NumSpec`) by a pass that finds the types: a small new pass on the tree, right after the parser, where `NumSpec` already sits.**
It knows `UInt64` and `Nat`, gives a number without a type `Nat` as Lean does, and changes each `Nat` operator's code to a checked one. A result of 2^64 or
more takes the stop that a full buffer takes today (status -2). Add `Nat` first. `Int` comes later and needs one extra rule (section 2).

## 1. Where `Nat` enters

| | types stage (before the parser) | parser | pass on the tree (after the parser) |
|---|---|---|---|
| knows where an operand ends | no | yes | yes |
| knows an operand's type | names only | yes, except plain numbers | yes, given the defs' types |
| `(3 + 4) + n`, `let k := 3; …; n + k` | no | the type is found after the `+` was written | yes |
| change | does not work alone | 21,000 lines of parser proof (M), large part touched | new pass; the parser changes a little |

* **Types stage:** not enough. It could only write `nadd a b` before `a`, so it would have to know where `b` ends. It must still know the type `Nat`, for structure fields.
* **Parser:** it already types each operand, but a plain number's type may be fixed only much later. It would have to go back and change what it wrote.
* **Pass:** `NumSpec` already works out which numbers are `UInt64` and which are `Nat`; today it only answers yes or no. The new pass also changes the operator's code. That is one
  word for one word, so the tree keeps its length.

**No design avoids the parser completely:** today it refuses `Nat` parameters, results and variables, and gives every `+` the type `UInt64`. Smallest change: the parser treats `Nat` and `UInt64` as the
same kind of word, and the pass keeps them apart. For that each def must hand on the types of its parameters and result; today only their widths survive.

## 2. The number rule

Today's rule is 445 trusted lines and about 9,000 lines of proof; its code is 19 % of the compiler's source text (M). Most of it copies the ORDER in which Lean decides types.

**Measured on 37,800 random defs with `UInt64` and `Nat`, against Lean:**
* "Make types agree, then make the rest `Nat`" gave Lean's value in all 11,345 cases compared.
* It also accepts 1,064 defs that Lean rejects. In every one, some plain number ends up a `UInt64`.
* **Correction (later the same day): this does not mean that `Nat` numbers need no order rule.** `let k := (match 3 with | 63 => 3 | _ => 64); if k < 5 then 1 else 2` contains only `Nat` numbers, and Lean
  rejects it. The 37,800 defs missed it; a denser test on `keep_round1_numfix` found it. The rule there therefore accepts a `let` or `match` block only where its type is known from outside. The result about values stands.

The reason: Lean never converts between `Nat` and `UInt64` by itself, so a wrong guess gives a type error, not another value. This is an argument plus tests, not a proof.

**So the special cases can go, for one local rule:** *a plain number that ends up a `UInt64` stands where its type is known (argument, def result), or its operator tree or comparison has an
operand of known type and nothing to the number's right contains a shift, `let` or `match`; and a block (`let`, `match`) stands only where its type is known.* (Known: parameter, call, prim, or a variable whose value has a known type.)

| the local rule, about 50 lines | |
|---|---|
| random defs: 16,200, accepted 3,276 | Lean rejects 0; 1,578 of 4,852 valid ones are lost (M) |
| the `strictgaps` probes, made to break such rules | none about numbers gets through; 4 about the type of `[]` do, so that small rule (`nilOk`) stays (M) |
| 441 probes and kernels that nano accepts today | 5 lost: `ksw`, `p091`, `p092`, `p258`, `p261` (M) |

* **Price:** `let k := 3; k + a` with `a : UInt64` is refused; one writes `let k : UInt64 := 3`. So `let x : T :=` must exist first. The compiler's own source has one such `let` that might be affected.
* **Gain:** `if 7 > 1`, `if 5 - 7 < 1` and `let v := 3; match v with …` with `Nat` results become valid. OWNER_REVIEW's open case (`let (k1, k2) := …; k1`, a `Nat` in Lean, a `UInt64` in nano) gets the right type.
* This is the strongest argument for the design. If the owner wants to keep all of today's accepted programs, the old rules must stay for `UInt64` and the gain is lost.

**`Int` is different: there the order changes the VALUE.** Lean converts `Nat` to `Int` by itself:
```
let k := 3 - 5; i + k                                       -- k is an Int:  i - 2
let k := 3 - 5; let w := a >>> 2; if w == 0 then i + k else i   -- k is a Nat:  i + 0
```
Simple inference gives `i - 2` for both, a wrong answer. The local rule refuses the second (M). **32,400 random defs did not find this**; I found it by hand, so testing alone is weak here.
With the local rule, no wrong value and no invalid program got through, except shifts of an `Int` (Lean wants a `Nat` amount): refuse them. Refuse automatic conversion too: write `Int.ofNat n`. That loses about a quarter of the valid random defs.

## 3. The clean stop

| operation | code after the plain instruction (E) | stops |
|---|---|---|
| `+` | compare the sum with an operand, jump: 2 instructions | sum ≥ 2^64 |
| `-` | 2 instructions, gives 0 below zero | never |
| `*` | about 5 instructions, one of them a division: `a ≠ 0` and `p / a ≠ b` | product ≥ 2^64 |
| `/ % == <` | as for `UInt64`: Lean's `x / 0 = 0` and `x % 0 = x` hold already | never |
| `<<< >>> &&& \|\|\| ^^^` | refuse at first: `n >>> 64` is 0 for `Nat`, but `n` for `UInt64` | |

* **No exit code per operation:** the jump goes to the stub that a full buffer uses. The abstract machine code has all the instructions already, so no target needs a new one.
  The trial's helper calls cost 45 instructions more for a `+`, and 0.47 s and 24 MB for a stop. Here a stop is immediate.
* **`Sem`:** the checked operator returns `Stop.cap`. CLEAN_STOP.md says its theorems then hold as they stand.
* **The meaning:** `emitXs` writes Lean's own `Nat` `+`. So "main denotes `out`" speaks about unlimited `Nat`, and the reader sees no check. The bridge already has `+`, `*` and `≤` on `Nat` literals; `-`, `/` and `%` are missing or partial.
* `RightOrStops` is about the user's Lean function, so it stays with the checked mode. Its native counterpart exists: **`nano_outcome_full`** (right output, or -2, or -1).

**What the owner would have to decide. Nothing is changed:**
1. The headline's text can stay word for word, but its premise `NoCap` then also means "no number reached 2^64". Is the old name acceptable, with a new comment?
2. Should `nano_outcome_full` stand next to the headline as an equal? The headline alone says nothing about a stopped run.
3. May "number too big" and "buffer full" share status -2? I recommend yes for now. A separate status changes `Stop`, the stub and the stop theorems.
4. Is a stop acceptable when Lean's answer is small, as for `(a * b) % 10`, or when the big value is in a `let` that is never used?
5. Is `let k : UInt64 := 3` instead of `let k := 3` acceptable (section 2)?

## 4. "It does not stop when the numbers fit"

**Provable once, for every program:** *if evaluating the program on this input gives a value, with every `Nat` result below 2^64 and every buffer below 2^21, then `NoCap` holds.* With enough
memory the run then ends with the answer. I proved this for today's operators (`noCap_of`, NoStop.lean on keep_round1_nattrial, 1,000 lines). It needs a case for each new operator and a move to the newer base.
* **Not true:** "if the final result fits, it does not stop" (see 4 above).
* **Not automatic:** that all numbers fit on a class of inputs is a fact about the user's program. For one given input, running `Sem` decides it.

## 5. Later: numbers of any size

These stay: the syntax, the types, the local rule, `emitXs` and the headline's text. These change: what a `Nat` slot holds (a small number, or a pointer to digits), the operators' code, their case in `Sem`, and memory. `NoCap` then no longer
speaks about numbers. To make this true, do now:
1. give ALL `Nat` operators and comparisons their own codes, also `/ % == <`, which need no check today;
2. keep "this slot is a `Nat`" in the tree up to the code generator; the generator must know which slots are pointers;
3. never promise 64 bits outside the stop. One limit is in the lexer: a number is 8 bytes in a token, so constants from 2^64 on are refused until that changes.

## 6. Cost and first milestone (all E)

| | trusted lines | code lines | proof lines | self_X |
|---|--:|--:|--:|--:|
| parser accepts `Nat`, defs hand on their types | +30 | 80 | 1,000–2,000 | +4 KB |
| the pass; the old number rule goes | +200, −400 | 500, −1,100 | 3,000–4,500 (about 9,000 go) | +40 KB, −100 to −150 KB |
| `Sem`, `emitXs`, code generator, 3 targets | +50 | 60 | 1,500–2,500 | +4 KB |
| bridge: `Nat` `- / %`, comparisons | 0 | 0 | 800–1,500 | 0 |
| section 4's theorem | 0 | 0 | 1,300 | 0 |
| `Int` afterwards | +100 | 250 | 3,000 | +15 KB |

The size gain is the weakest number: it assumes the old rule's code shrinks with its text. If it holds, `Nat` makes the compiler smaller, which helps with the 1 MB limit. I expect the parser and pass proofs to be the main risk.

**What it frees:** 29 of the 390 counted programs need only `Nat` (7 only `Int`). Some of the 29 recurse on a `Nat` in a form nano's loop does not take (`even`, `factorial`), so `Nat` values alone free fewer. I did not count them.

**First milestone, rules only, no compiler change:** the pass as a Lean definition with `Nat` `+ - * / %` and comparisons, on top of the types stage; compared with Lean on random programs, the probes and `strictgaps`, for verdicts and values; and
Lean's own term against `emitXs` for each program. Then the owner decides 1 to 5, and only then the compiler changes.

**I would abandon this design if**
* one program over `UInt64` and `Nat` shows a value different from Lean's (then order matters for `Nat` too, and the simple rule is wrong);
* the local rule loses more than a few percent of natural programs that use `Nat`. My 441 programs have almost none, so this is not tested yet;
* the parser change turns out not to be small.

Not checked: ARM and x86 sizes; the cost of `*` on real processors; `Nat` inside structures. I asked STRICT-GAPS about section 2 and have no answer yet.
