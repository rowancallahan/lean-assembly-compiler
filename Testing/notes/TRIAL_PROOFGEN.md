# TRIAL_PROOFGEN: checking a Lean program and nano's reading of it

Branch `keep_round1_trialexport`, on green b05e1272, 2026-12-27, Lean 4.35.0-rc3. Files: `Testing/trialexport/`, and `Testing/nattrial/` for `Nat` and `Int`.
Spec/, Nano/, Main/, bridge/ are unchanged. Numbers are measured here unless marked E (estimate).

**Role (owner's decision, 2026-12-27): nano stays usable without Lean.** So structures come into nano's own front end (session STRUCT-NATIVE). This tool is
(1) an optional check for people who have Lean, and (2) the test for nano's own front end. The recommendation in TRIAL_EXPORT.md is superseded.

## The statements (for the owner's review)

**On RISC-V, for one program** (`join/join.sh USER.lean` makes and checks it; `m` is the user's own Lean function, `nano.src` the program's text):
```lean
theorem m_on_riscv (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk nano.src) = some code)              -- nano makes `code` from the text
    (started : StartCorrect riscv start call code.code input)          -- code and input are loaded, registers set
    (memory : memoryNeeded code input ≤ call.workLength)               -- enough work memory
    (capacity : NoCap nano.src input)                                  -- no list of the program reaches 2^21 entries
    (fits : (m input).length ≤ call.outputLength) :                    -- the output block is large enough
    ∃ finish, Finishes riscv start call (m input) finish
```
`riscv` is Sail's model. Built and checked here against the real model for 5 programs, and `leanchecker` accepts the one tried. It uses 77 axioms, all of them already used by nano's own
RISC-V theorem `C_correctLO` (74 are the model's). Not proved: that the code *file* is `code`; it is made by running nano on a C interpreter and tested.

**The general form behind it**, for every machine and every correct compiler:
```lean
def CodeComputes (src : List UInt8) (f : List UInt8 → List UInt8) : Prop :=
  ∀ (machine : Machine) (compile : SrcC → Option CompiledA), CompileCorrect machine compile →
    ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
      ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
        (StartCorrect machine startState call compiled.code input) ∧ (memoryNeeded compiled input ≤ call.workLength) ∧
        ((f input).length ≤ call.outputLength)) →
      ∃ finishState, Finishes machine startState call (f input) finishState
```

## 1. The test for nano's front end: `oracle.py`

`oracle.py < LIST`: for each program, does the program that nano reads compute Lean's `m`? One line of JSON each:

| answer | meaning |
|---|---|
| `proved` | Lean's kernel accepted `CodeComputes text m` |
| `different` | the two give different outputs; an input is shown. **A bug in nano's front end** |
| `wrong_accept` | nano accepts, Lean gives an error. **A bug in nano's front end** |
| `refused` | no proof, and no difference on 48 inputs. Says nothing about nano; the open goal is shown |
| `lean_rejects`, `nano_rejects`, `timeout`, `tool_bug` | as named |

It does not depend on how nano rewrites a program: it proves nano's own term equal to Lean's def, whatever that term is. A structure in the Lean program may be nested pairs
in nano's table (STRUCT-NATIVE's design), and nano may add helper defs.

| programs | proved | other |
|---|--:|---|
| examples, kernels, probe set, `strictgaps` probes (1,093) | 639 | 0 wrong; neither or only Lean accepts the rest |
| STRUCT-NATIVE's named cases with its own lowered text | 35 of 35 | |
| its random structure programs that nano accepts | 226 of 227 | 1 timeout |
| 300 pairs with one token of the Lean side changed | 5 | none of the 5 changes has an effect (checked by hand); 91 `different`, 32 `wrong_accept`, 171 `refused`, 1 timeout |

Speed: the 1,093 programs take 53 s, random structure programs run at about 140 per minute. Each worker needs 0.2 GB beside the shared library. By default the step "nano reads this text as this table"
is computed by compiled code; `--text-in-kernel` checks that too (seconds per program).
Not covered yet: enums and `Option` as tagged words. That can only be written when nano's encoding of them is fixed.

## 2. The optional check: `nanoc.sh USER.lean`

One command from a Lean file to nano text, code for RISC-V, ARM and x86-64, the theorem, and a report with the statement in full. The code files are only tested against Lean, on 50 inputs each; the
report says so. For ARM and x86-64 the theorem is `CodeComputesLoaded`, the same with the condition that the loader mapped the blocks; it is not yet joined with their compiler theorems.
The step "nano reads this text as this program" is now proved for every text. The last exception, a `let` ended by its line break, is closed: 9.6 KB in that style take 97 s and 3.1 GB.

**`Nat` and `Int`** (NAT-TRIAL's rules, merged; see NAT_TRIAL.md). Each number is one word; a result that does not fit stops the program with status -2 and no output. The theorem has a second part,
`RightOrStops`: every run stops visibly or ends with exactly `m input`. That it stops *only* when a number does not fit is tested, not proved. The same mode allows any recursion Lean accepts.
Programs without them keep the statement above and today's proofs; every test set asserts this.

**Proved, but no code.** 13 programs of the earlier fuzz runs had a proof, but nano's compiler gave no code. The reason is the same for all: the code generator allows a def
250 words for its parameters and local variables together, and they need 254 to 505. `nanoc.sh` now stops with exit code 3 and names the def (`why.py`; it also names the stage for any other rejection).

## Results

(the full gate is being repeated on this version; the table follows)

**When the tool was wrong, the kernel said no.** In the first fuzz runs Lean's kernel refused 15 proofs (an earlier report said 12; two small runs were not counted). No theorem existed, so nothing wrong was claimed. Causes, all fixed:

| cause | programs |
|---|--:|
| a test's decision procedure no longer fitted after an operand had been given a name | 4 |
| in tests such as `p ∨ p` the tool took one side for the other | 1 |
| while comparing two forms of the program, the kernel started to run it, with numbers counted one by one | 10 |

**What a new rule in nano costs here.** Two merges of green so far. Smaller code (d1): nothing. The stricter number and name rules: nothing for the oracle; for generated text one line, because a def
may no longer be called `set` or `max` (the tool now writes `set_`). In general the oracle needs work only when nano represents a *type* in a new way.

## The gate

`gate.sh fast`: a sample of every set, 149 s on 4 cores after the build. `gate.sh full`: every set. Both stop at the first failure and use a copy of the build. In `main_checks.sh` it is
the new step `proofgen`, off unless `PROOFGEN=1` (or `full`); with `ROOT=1` the step also builds the joining theorem.

## Next

1. The owner: the wording of `CodeComputes` and `RightOrStops`.
2. When STRUCT-NATIVE's stage is in `emitXs`: call the oracle with the program itself as text, in its fuzzer.
3. Enums and `Option` in the oracle, when their encoding is decided (1 to 2 days, E).
