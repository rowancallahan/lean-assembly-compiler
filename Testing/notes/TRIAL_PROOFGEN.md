# TRIAL_PROOFGEN: checking a Lean program and nano's reading of it

Branch `keep_round1_trialexport`, on batch_next5 10bdb90f, 2026-12-27, Lean 4.35.0-rc3. Files: `Testing/trialexport/`, and `Testing/nattrial/` for `Nat` and `Int`.
Spec/, Nano/, Main/, bridge/ are unchanged. Numbers are measured here unless marked E (estimate).

**Role (owner's decision, 2026-12-27): nano stays usable without Lean.** So structures come into nano's own front end (session STRUCT-NATIVE). This tool is
(1) an optional check for people who have Lean, and (2) the test for nano's own front end. The recommendation in TRIAL_EXPORT.md is superseded.

## The statements (for the owner's review)

**For one program on RISC-V** (`join/join.sh riscv USER.lean` makes and checks it; `m` is the user's own Lean function, `nano.src` the program's text).
Testing/trialexport/EXAMPLE.md is one page with a program, this theorem as printed, and each hypothesis in words.
```lean
theorem m_on_riscv (code : CompiledA) (input : List UInt8) (start : riscv.State) (call : Call)
    (compiled : compileC (SrcC.mk nano.src) = some code)
    (started : StartCorrect riscv start call code.code input)
    (memory : memoryNeeded code input ≤ call.workLength)
    (capacity : NoCap nano.src input)
    (fits : (m input).length ≤ call.outputLength) :
    ∃ finish, Finishes riscv start call (m input) finish
```
`join.sh arm` and `join.sh x86` give the same on DeepMind's ARM model and Kraken's x86-64 model, with the loader's contract as one more hypothesis. Built and checked here for 5 programs on
ARM and x86-64 and 6 on RISC-V, against the real models. Axioms: Lean's 3 standard ones on ARM and x86-64; 77 on RISC-V, all of them already used by nano's own theorem `C_correctLO`.
Not proved: that the code *file* is `code`. It is made by running nano on a C interpreter, and tested.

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

**The dense run** (`densefuzz.py`, wave1 b7e519d8, 10,000 programs full of small numbers, each of which may be a `Nat` or a `UInt64` in Lean, and 10,475 changed ones):

* 5,539 proved, 0 `different`. The feared case, both accept and mean different values, was searched for with expressions that tell a `Nat` from a `UInt64`, and not found.
* 209 wrong accepts by the reference front end. The 72 in the main run are 7 known gaps and one new one: a pair with a number and a shift, `if a < b then (3, b <<< 3) else p`.
* **nano's compiler accepts more than its reference front end.** For 550 programs (e.g. `let (x, y) := (b, 1); x`) the reference has no Lean term, so no theorem speaks of them: verdict `no_term`.
  542 of them agree with Lean on 48 inputs, 8 Lean rejects. Decision: the compiler will reject them too.
* The programs are in `wrong_accepts.txt` and `no_term.txt`, for the session that changes the number rule.

Speed: the 1,093 programs take 53 s, random structure programs run at about 140 per minute. Each worker needs 0.2 GB beside the shared library. By default the step "nano reads this text as this table"
is computed by compiled code; `--text-in-kernel` checks that too (seconds per program).

## 2. The optional check: `nanoc.sh USER.lean`

One command from a Lean file to nano text, code for RISC-V, ARM and x86-64, the theorem, and a report with the statement in full. The code files are only tested against Lean, on 50 inputs each; the
report says so.
The step "nano reads this text as this program" is now proved for every text. The last exception, a `let` ended by its line break, is closed: 9.6 KB in that style take 97 s and 3.1 GB.

**`Nat` and `Int`** (NAT-TRIAL's rules, merged; see NAT_TRIAL.md). Each number is one word; a result that does not fit stops the program with status -2 and no output. The theorem has a second part,
`RightOrStops`: every run stops visibly or ends with exactly `m input`. That it stops *only* when a number does not fit is tested, not proved. The same mode allows any recursion Lean accepts.
Programs without them keep the statement above and today's proofs; every test set asserts this.

**Proved, but no code.** 13 programs of the earlier fuzz runs had a proof, but nano's compiler gave no code. The reason is the same for all: the code generator allows a def
250 words for its parameters and local variables together, and they need 254 to 505. `nanoc.sh` now stops with exit code 3 and names the def (`why.py`; it also names the stage for any other rejection).

## Results

Full gate on this version (4a1d60f6), 78 minutes on 4 cores beside a build. "Proved" includes: B2 makes code, and the code gives Lean's output on every input tried.

| set | proved | other |
|---|--:|---|
| structures, enums, `Option`, `do` | 46 of 47 | 1 (a `Buf` read from a structure twice): proved, but B2's ownership check refuses the text |
| examples, kernels, `narrow/` | 9 of 9, 34 of 34 | text check in the kernel |
| probe set | 400 of 400 | text check by compiled code |
| random programs | 1,436 of 1,500 | 59 are not valid Lean, 3 have no code (250 words), 2 refused with a clear message (Lean uses `UInt64 % Nat` there, nano has no such operator) |
| random programs with `Nat` | 239 of 250 | 9 refused (constants of 2^64 or more), 2 skipped by the test |
| random programs with `Int` | 242 of 250 | 8 refused (constants) |
| loops by `match n with`, buffers handed on (`newforms.py`) | no refusal in 4,047 | generators of `counter/` and `own/`; most counter loops are refused by nano or Lean; 247 also through generate mode |
| ordinary Lean forms | 49 of 61 | 12 not supported, listed in `pgforms.py` |
| one token of the Lean side changed | 1 of 60 | proved, so the change has no effect (`a + 2^63` became `a - 2^63`, the same word); 59 get no theorem |

**When the tool was wrong, the kernel said no.** In the first fuzz runs Lean's kernel refused 15 proofs (an earlier report said 12; two small runs were not counted). No theorem existed, so nothing wrong was claimed. Causes, all fixed:

| cause | programs |
|---|--:|
| a test's decision procedure no longer fitted after an operand had been given a name | 4 |
| in tests such as `p ∨ p` the tool took one side for the other | 1 |
| while comparing two forms of the program, the kernel started to run it, with numbers counted one by one | 10 |

**What a new rule in nano costs here.** The oracle: nothing so far, for four rule changes. Generated text: it depends. Smaller code cost nothing, the name rule a few lines. The stricter number rule of
b7e519d8 broke 35 of 250 random `Nat` programs, and the new rule of NUM_RULE.md broke nearly all generated text, because it wants the type of a block (`let`, `match`) to be known from outside.
One change repaired both: where the text does not show the type, the block becomes the argument of an identity function; one small lemma, about 40 lines of tool, half a morning. It missed one
form: nano has no identity function on lists, and all 250 random `Int` programs were refused until an inner `let` was moved out of a list's `let` (15 lines, no lemma). In every case the
tool stopped with an error; no wrong theorem. Expect such work again when nano's rules about types change.

**Tried on the next front ends** (scratch merges, 2026-12-27). *Structures in nano's own front end* (`keep_round1_structnative` b07d376e): the oracle takes the structure program itself as text;
559 of its first 2,500 random programs proved, no refusal, no difference; the others are refused by Lean or nano, 4 crash Lean, 2 hit the time limit. Generate mode needs no change. `TextFast.lean` follows the new layout
rule; gate step `structprogs.py`. *`=` `∧` `≤` in conditions* (`keep_round1_propcond` 269c3cf3): no change needed, 722 of 722 programs proved.
*Enums* (`keep_round1_enumbool` bb5c6be0): in the oracle. nano gives a constructor as its number, and tests no last arm, so "nano's function = the user's function" is false for a number that is no constructor.
The tool therefore makes nano's own function a Lean def `low.f`, and proves `low.f (enc x) = enc (f x)` for every `x` of the user's types; the theorem about `m` is as before. `Bool` (`keep_round1_boolstage` 05959f75) is the enum `false`, `true`.
Programs of these branches: all of `enumnative/grid.py`, `names.py` and both `cases.py`, none refused by the tool, none different. `==`, `!=`, `=`, `≠` on enums with `deriving` (`keep_round1_enumeq`): the same test on the numbers; `enumeq/cases.py` all proved, of its large `grid.py` only samples.

*Types whose constructors have fields, and `Option`* (`keep_round1_optionbuild`): in the oracle, as an extension of the enum part (`Enums` in `ProofGen.lean`, 80 lines more). `enc x` is the constructor's number and `get_i_k x` field `k` of
constructor `i`, with the value that nano writes as 0 for any other constructor; so `enc (f x) = low.f (enc x)` holds as an equation, and a `match` is a chain of tests as for enums. `sumprogs.py`: all 244 programs that nano accepts of 724 proved; of 224 damaged ones 7 proved, with equal outputs.
`TextFast.lean` follows the layout rules of buffer fields and of `Option`.

**Large constants.** A test such as `a * 2^63 == 5`, or a `match` on it, could make Lean's kernel count to the constant, when it compared two forms of the same program. The forms found are fixed (fixed cases in
`structpairs.txt` and `narrow/BigMatch.lean`). Two of the 2,500 programs above still do it, in a long `m` with nested structures. The effect is a time limit or a kernel error, never a wrong theorem.

**Names nano refuses.** A def may not have a name of Lean's library. nano's compiler compares only hashes, so it also refuses a few harmless names: 10 of 20,200 tried, about 1 in 2,000.
`nanoc.sh` names the def and the reason; the names the tool generates avoid them.

**Is the file the code of the theorem?** For small programs yes, as an optional step: `compiled/code.sh riscv|arm|x86 USER.lean` proves `m_on_riscv` (`m_on_arm`, `m_on_x86`) without the
hypothesis `compiled`; `code` is the literal list of bytes, and the axioms are those of the compiler's own theorem (77; 3; 3). Lean's kernel evaluates nano's compile function on the text.
What stays trusted is the script's byte-by-byte comparison of the file with that list, and the loader. Memory grows with the text: Example (487 bytes) 5 to 6 GB and 85 to 100 s, 694 bytes
7.4 GB (RISC-V) and 8.4 GB (x86-64). The limit is about 1,000 bytes of nano text on a 15 GB machine; the script estimates first, says "too big", and caps the process.

## The gate

Which fault each step notices: TRIAL_GATE_FAULTS.md. `gate.sh fast`: a sample of every set, 149 s on 4 cores after the build. `gate.sh full`: every set. Both stop at the first failure and use a copy of the build. In `main_checks.sh` it is
the new step `proofgen`, off unless `PROOFGEN=1` (or `full`); with `ROOT=1` the step also builds the joining theorem.

## Next

1. The owner: the wording of `CodeComputes` and `RightOrStops`.
2. When STRUCT-NATIVE's stage is in `emitXs`: call the oracle with the program itself as text, in its fuzzer.
