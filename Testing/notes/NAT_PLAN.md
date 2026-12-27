# `Nat` in the compiler: build plan

2026-12-27. **Nothing here is started; `Nat` goes into the compiler only after the owner has answered the five questions below.** Steps 1 and 2 do not need the answers.
File sizes are counted on `keep_round1_counter`; proof lines are guesses. Base: `NAT_NATIVE.md` (design), `NAT1.md` (tested prototype of the rules).

## Steps

Each step merges on its own and leaves every program that is accepted today accepted, with the same meaning.

| | step | what a user gains | waits for the owner | proof lines, new or changed |
|---|---|---|---|--:|
| 1 | `>` with its own code; `=`, `≤`, `≥` | two instructions fewer per `>`; `if a = b`, `a ≤ b` | no | 400–800 |
| 2 | B: the counter of a loop at any place | `def f (a : UInt64) (n : Nat) …`, `\| a, 0 => …` | no | 1,000–1,800 |
| 3 | `Nat` as a type: parameter, result, `let`, tuple field, argument, `<`, `==`, number patterns, the `n` of `\| n + 1` as a value | counters and sizes as data, no arithmetic yet | yes: 5 | 3,000–5,000 |
| 4 | `+ - * / %` on `Nat`, with the clean stop | 8 of the ten outside programs, together with 1, 2 and the later steps | yes: 1 to 4 | 2,000–3,500 |
| 5 | theorem: no needless stop | a stop means that some number or buffer was really too big | no, after 4 | 500–1,000 |

I recommend this order. Step 1 first, because `>` is the one place where today's rewriting would give a wrong value with `Nat`.
Step 3 without step 4 is of little use to a user; it is a step of its own because it holds the largest risk and can be tested alone.

### 1. `>` with its own code

Today `a > b` becomes `(a ^^^ M) < (b ^^^ M)`. That is wrong for a `Nat`, and a text can write the same form itself. The comparison table (`Nano/Base/CmpTab.lean`) already has the column that
exchanges the operands in the machine test, so `>` becomes one more row, and `<=` its negation.
* **Files:** `CmpTab`, `ExprSpec` (the term), `DsSpec` (`cmpDs` keeps the token), parser (one more comparison), `Codegen/Gen` and `GenArm`, `Emit`; proofs next to them. 17 files read the table; most go over all rows.
* **Risk:** the number rule needs the operands in source order. They stay in it; that was the reason for the present form.
* `=` and the signs `≤ ≥` are new tokens for tests that exist. In Lean `if a = b` is not the same term as `if a == b`: `emitXs` must write Lean's.

### 2. The counter at any place

* **Specification:** `ParSpec` (about 45 lines), `ExprSpec` (the order of arguments), `CtrSpec` (the match form at any place). It exists and is tested: `counter.patch` in commit c2fbc58e.
* **Idea:** inside nano the counter stays first in the call; only the def's type and Lean's term keep the source order. Code generator, `Sem` and ownership stay as they are.
* **Files:** 28 name the counter kind. Parser 9 (`ParRunLoop`, `ParRunDef`, `ParRunHdr`, `ParRunSelf`, `MainTyP`, `ParInduct`, …), `Nano/Expr` 5, `bridge/` 11.
* **Risk:** the arguments are then evaluated in another order than written. A run has no side effects, so only which of two stops comes first could differ, and both have status -2.
* **Why not wait for step 3:** the parent task put B and `Nat` together so that the 25 files are repaired once. They are different repairs: B changes the position, step 3 the kind. If the owner says yes soon,
  do 2 and 3 on one branch; if not, 2 stands alone.

### 3. `Nat` as a type

* **Specification:** `ParSpec`: `Nat` and `UInt64` are both one word, and each def hands on the types of its parameters and results (26 lines changed, tested). `NumSpec`: one more operand type (`NatPass.lean`, 321 lines with
  comments). `emitXs` writes `Nat` in types and numbers. `Sem` does not change: a `Nat` is a word.
* **Files:** `Par1`, `NumC` (323 lines of code) and their proofs `NumSound`, `NumBase`, `NumOpen` (1,986 lines), `EmitSome` and `AcceptP` (1,573; the theorem that every accepted program has a term), `Emit`, `Correct`; in `bridge/` the types of
  parameters and `Nat` numbers.
* **Risks:** (a) the largest proofs of the parser move; (b) the rule is argued and tested, not proved to be Lean's: `grid.py` with `NAT=1`, `fuzz_nat.py`, the term check and the planted mistakes must be gate steps from this
  step on; (c) the types should be kept in the tree up to the code generator, for numbers of any size later.
* `| n + 1 => …` with `n` as a value: one clause in the parser; 200 to 400 of the proof lines. 8 of 45 natural programs need it.

### 4. Arithmetic with the clean stop

* Every operator on `Nat` gets its own code, also `/` and `%`, which need no check. A result from 2^64 on jumps to the stop that a full buffer uses (status -2). `-` gives 0 below zero.
* **Files:** `OpTab` (five rows and a column "stops"), `SemCore` (`.error .cap`), code generator with its three targets, `Run/CapNode`, `Run/CapRun`, `Run/SafeRun`; in `bridge/` the model's `-`, `/`, `%` on `Nat` numbers. About 34 files read the
  operator table.
* **Risks:** (a) an operator that can stop is new: today only buffers stop, so statements of the form "an expression gives a word" get a second case; (b) `*` needs a division, or the high half of the product; the first is about
  5 instructions; (c) the numbers in the bridge.
* `MUST_FIX_NAT_64BIT.md` asks for a theorem about the stopped run next to the headline before the merge. It exists (`nano_stop_capacity`, `nano_outcome_full`) and should hold as it stands.

### 5. No needless stop

*If the evaluation of the program on this input gives a value, with every `Nat` result below 2^64 and every buffer below 2^21, then `NoCap` holds.* Proved for today's operators on `keep_round1_nattrial` (`NoStop.lean`, 1,000 lines); it needs a case
per new operator and the move to the newer base. The premise speaks of every result in the run, also of a `let` that is never used.

## `Bool` results, and `match` on any `Nat`

* **`Bool` results** (isPrime, daysInMonth): in the enums stage. `Bool` is an enum with two values and needs what every enum needs: a type name for a word, `true` and `false` as values, a `match` on them. Extra for `Bool`:
  `if leap y then`, and a comparison as a value (Lean's `decide (a < b)`). Step 3 already hands on types per word, so enums should come after step 3 or share its parser change. Building both side by side would do that change twice.
* **`match e with | 0 => Z | k + 1 => S` on any `Nat`, without recursion:** after step 4, as a rewrite to `if e == 0 then Z else (let k := e - 1; S)`, with a mark that `e` must be a `Nat` (Lean refuses `k + 1` on a `UInt64`). Lean's term is
  another one, but equal; the term check must prove it, as it does for `match` on numbers today. Small, about 40 trusted lines. No enums needed.
* **`match e with` that recurses on a parameter** (powMod): A and step 2 cover it.
* **`n + 2`, two self-calls on `n` and `n + 1`** (`fib`): not covered by anything here.

## Questions for the owner (from `NAT_NATIVE.md`), with my advice

| | question | advice |
|---|---|---|
| 1 | the headline's premise `NoCap` then also means "no number reached 2^64": keep the name? | yes, with a new comment |
| 2 | should `nano_outcome_full` stand next to the headline as an equal? | yes |
| 3 | one status for "number too big" and "buffer full"? | yes, for now |
| 4 | may a run stop although Lean's answer is small, as for `(a * b) % 10`? | yes, until numbers of any size exist |
| 5 | is `let k : UInt64 := 3` acceptable where `let k := 3` would be a `Nat`? | yes; no natural program needed it |

## Limits to watch

* **Code size:** the compiler is 594 KB after the counter step; the known limit is about 1.1 MB. Steps 1 to 4 together: my guess 40 to 70 KB.
* **Memory of the build:** `Expr.SelfSrc` was the first limit once (13.8 GB at 417 definitions, 7.7 GB after a repair); every step adds definitions (472 now).
* **A wrong value is the worst outcome.** It can come from two places only: the type of a number (step 3) and an operator without its check (step 4). Both have a random test with planted mistakes.
