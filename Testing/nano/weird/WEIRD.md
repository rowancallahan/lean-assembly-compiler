# Round five: only new texts (SPEC_DIFF.md, con-leche's main theorem, the Box, the list syntax)

State: branch `keep_round1_weird2` with `keep_round1_extras` merged in, 2027-01-01. Attacked the four texts named: `Testing/notes/SPEC_DIFF.md` (`keep_round1_optionbuild`), `Testing/notes/conleche/STATEMENT.md` (`keep_round1_memory`, `09f4dec02`), `Testing/restricted/Box/Interface.lean` (`keep_round1_restricted`), and the list syntax at `7c6dc6945`. Four, not ten — the fourth (G4) did not reach a Lean proof and says so. Strangest first.

| | What | Shown by | Proposal |
|---|---|---|---|
| G1 | **`CompileCorrect` and `CompileReports` never apply to the same run, so neither forbids a correct compiler from lying on the status register.** `CompileCorrect`'s only word on the status register is `≠ oomFlag`; it pins the output bytes and the length register exactly, but not the status value itself. `CompileReports` forces status to `outputFlag` (-3) only when the output does **not** fit the block — the opposite of `CompileCorrect`'s own hypothesis. So on a run where the output does fit and is written byte for byte correctly, a compiler may still set status to -3 ("output too long"), and both theorems hold. A caller that treats -3 as failure throws away a right answer that was sitting in the output block all along, exactly as the length register said | reading, `Spec/Alloc.lean:132-151` beside `SPEC_DIFF.md` §3. Not proved for a real compiler: the one proof technique that works for an arbitrary program type (`any_code`'s "claims more memory than exists") is vacuous here too, and does not show a compiler that truly computes anything; a genuine witness needs a named real compiler, which this round did not build | **repair in the specification**: add a success value (say, status = 0) to `CompileCorrect`'s own conclusion. Standing "beside" `CompileReports` is not enough, since their hypotheses are opposites |
| G2 | **nano's new list-literal syntax refuses an expression that the identical value, spelled one way over, runs clean — and Lean accepts the refused spelling outright.** `[0 - 1]` (no type ascription) is refused by nano. `[(0:UInt8) - 1]` and `put [] (0 - 1)` are both accepted, by nano and by Lean, and both give `0xFF`. Lean also accepts the bare `[0 - 1]` (the element type comes from `m`'s own return type) | run, `weird.py` on `neg_lit` / `neg_lit2` / `neg_put` (below) | **repair in nano**: the list-literal elaborator should accept what a function argument of the same element type accepts; failing that, say why it refuses (as S1 already asked for refusals in general), not go silent |
| G3 | **The Box's Promise permits a box that serves nothing at all.** A decision that always answers `.stop` — never reads, never writes, never prints; the program halts at its very first system call — keeps the Promise in full: trivially inside every window, memory never changes size, the disk never changes, and the run cannot depend on anything since it depends on nothing. Only `Serves` asks that a call does what it says; the Promise alone is silent on that, exactly where the owner's own note says "prints any address" already slips through | proof, `stopper_keeps_promise`, `Testing/nano/weird/BoxPromise.lean` (axioms: `propext`, no `sorry`) | allow, with a note: say plainly that the Promise is a safety bound, not a service guarantee, everywhere it alone is sent to a restricted reader |
| G4 | **All four, now answered from real source.** con-leche moved to `leanprover/con-leche`; commit `80cb2127a8f3c8...` is there (the old `dwijayuda` address no longer has it). (1) a one-point (or any degenerate) model is excluded **twice over**, neither time by `out_unique` itself: `SetTheory V`'s own seven clauses alone already forbid a one-point `V` (`upair v v` can only be `v`, forcing `Mem v v`; `regularity` on the resulting nonempty `{v}` then forces `¬ Mem v v` — checked against the real class, both the old and the new). And separately, `out_unique` (`Joint.lean`) rests on `encL_sep` (`bridge/Bridge/Close/Sep.lean:210`), which needs none of that: it is byte-at-a-time (`encL_at`) down to `u64_sep` down to the one stored prelude fact `bool_sep : false = true → False`, whose *own* `ModelOf` clause (`IsModel.lean:226`) forces `false` and `true` to denote different sets in *any* model at all — `False` denotes `∅` (forced the same way, by `False.rec`'s clause) and a model making `false = true` would have to put something in `∅`. So no model of the real prelude, one-point or not, can collapse two distinct byte lists under `2^64` — this is a real, checked (non-`sorry`) theorem, not a gap. (2) `Expr.eval` (`IsModel.lean:139`) is total by structural recursion and says, in its own words, that "some terms denote junk: a projection out of something that is not a structure value denotes whatever that pair chain's component is, and a constant used at the wrong number of levels reads the first values" — and calls this harmless because the checker only ever feeds it closed, well-formed terms; nothing stops two syntactically different meaningless terms from denoting the same junk, but `MainIs`/`out_unique` are never applied to one — they take `hemit : emitXs src = .ok o`, fixing `o` to real compiler output. (3) `preludeOkB` (`Bridge/Close/PreludeX.lean`/`PreludeOk.lean`) is a plain decidable Bool syntax check (names present, types matching, no name clash) — it says nothing about what a model makes of `UInt8`/`List`/`Nat`, and `PreludeOk` separately demands `∃ model, IsModel V model (...)`, so yes, a model can interpret these non-standardly (nothing here is categorical) — but it cannot matter to `out_unique`, since that proof only uses the forced *recursor* equations (`RuleHolds`, which `IsModel` makes non-negotiable for every declared inductive) plus `bool_sep`, never anything about what "extra" elements the model's `V` happens to carry. (4) `Consts pre o := (· ∈ constantsOf (pre.toList ++ Close.progDecls o))` and `MainIs` names the fixed constant `nm "m"` directly; the compiler's own `progDecls` always emits one ("every def but `m` has its name in `nanoProg`"), so a compiler-emitted `o` always has it. A hand-built `o` omitting `m`, or giving it another type, is never `emitXs`'s output, so no theorem here (`nano_theorem`, `out_unique`, `every_model`) ever has a hypothesis that could apply to it — `IsModel` would simply leave `model (nm "m") []` wholly unconstrained, and `Expr.eval` would still return some (junk) value for it, same as (2) | files read in full: `ConLeche/IsModel.lean` and `ConLeche/SetTheory/Core.lean` (`leanprover/con-leche` at `80cb2127a8f3c8682cf2e6df4715a0b0052b3506`); `Testing/notes/conleche/lean437.patch` on `keep_round1_memory` for `MainIs`/`Consts`/`out_unique`/`every_model`/`some_model` (`Main/Joint.lean`, `Joint.lean:268,332`) and `bool_sep`/`PreOk`/`preludeOkB` (`Bridge/Close/PreludeX.lean:2513`, `.../PreludeOk.lean:5813,8698`); `bridge/Bridge/Close/Sep.lean:195-210` for `encL_sep` on this worktree's current tree (unchanged by the patch); proof `no_one_point_set_theory` (`ConLecheCheck.lean`) checked clean against **both** the pinned rev's and the new repo's real `SetTheory` class, no axioms, no `sorry` | none — closed |

The list cases, run against nano and Lean:
```
=== neg_put | 00
def m (x : List UInt8) : List UInt8 := put [] (0 - 1)
=== neg_lit | 00
def m (x : List UInt8) : List UInt8 := [0 - 1]
=== neg_lit2 | 00
def m (x : List UInt8) : List UInt8 := [(0:UInt8) - 1]
```
`neg_put`: SAME, `0xFF`. `neg_lit2`: SAME, `0xFF`. `neg_lit`: nano refuses; Lean does not (no error printed).

Tried and found nothing new: `::`/`++` mixed with `rd`'s `UInt64` result refuses on both sides (a type mismatch, not a surprise); `[300, 256, 255]` (wrapping numerals inside a literal) is accepted and SAME on both sides, `0x2c00ff` — the same wraparound `put o 256` already showed (round one, B8), just inside `[...]` too.

---

# Round four: the lines that are to enter Spec

State: branch `keep_round1_weird2`, 2026-12-31. Attacked: A5 (`RunsTo`, `StartReturns` with `returnOutside`) and `CompileServes`. All theorems are in `Broken.lean` (no `sorry`). Strangest first.

| | What gets through | Theorem | Proposal |
|---|---|---|---|
| F1 | **A caller whose return address is not a multiple of 4 is outside every theorem, and A5 does not change that.** On x86-64 a `call` leaves any byte address, so about three call sites in four are not covered; on RISC-V with compressed instructions (the usual `rv64gc`) every other one. ARM is not affected | `odd_caller` | **repair in the specification**: ask for the alignment the machine asks for (x86: none; RISC-V with C: 2) |
| F2 | **The list of named programs protects only itself.** A compiler may turn every other program into any bytes it likes, by claiming they need more memory than the machine has, and `CompileCorrect` and `CompileServes` both hold | `junk_elsewhere` | known (A1); say in the owner's text that `CompileServes` closes it for the listed programs only |
| F3 | **A compiler that knows four programs and refuses all others** satisfies every line. Every correct compiler can be cut down to it | `only_the_named` | allow, and say it; a longer list only moves the edge |
| F4 | **`CompileServes` alone is about no code and no language**: a made-up "language" (the text is looked up in the list) and empty code with no memory serve it | `serves_with_no_code` | the line in Spec that uses it has to name nano's `ofText` and to stand together with `CompileCorrect`, never alone |
| F5 | **The output block may begin 1, 2 or 3 bytes behind the return address.** `returnOutside` speaks of one byte, `returnOutsideCode` of four but only against the code. With A5 memory is there: the caller's next instruction, and the run may write its answer over it | `output_on_the_caller` | allow: a repair would be one more assumption on the caller, and so a weaker theorem. A caller who puts the output block over its own code gets what it asked for, and the statement says exactly which bytes change |

Cannot happen: a return without a step when there is code (`return_takes_a_step`); two different first returns (`returns_once`); a run that never returns (`RunsTo` is finite by construction).

Not proved either way: `CompileCorrectTo` compares memory only at the start and the end, so code may overwrite the caller's memory in between and put it back. The present statements allow the same.

Found on the way: **`Nano/Main/ReturnTo.lean`, the file with the A5 lines, is not in the candidate d65598eb** nor in `keep_round1_lists`. It was added in aa67a710, and the merge ffabd4f1, which has that commit as a parent, does not contain it.

---

# Round three: around the statuses and the edges

State: `keep_round1_weird2` with the gate candidate d65598eb merged in, 2026-12-31. No wrong compilation: wherever nano and Lean both answered, they agreed. `run.sh` runs all of this (`programs3.txt`, `status3.sh`). The strangest first. Eight, not ten.

| | What nano does | What Lean says | What the theorem says | Why it surprises | Run |
|---|---|---|---|---|---|
| S1 | A text it refuses (junk, a byte order mark, a name such as `α`) gives **status 1, "ok, empty output"**, 0 bytes, and the runner exits 0. No message | junk and the mark: errors. `α`: fine, 2 | nothing: `compileC` is `none`, so no theorem about the program applies. The compiler itself is a program whose output is empty, and empty output is status 1 | a syntax error looks like success. A build script sees exit 0. An editor that adds a mark breaks the program without a word | `e_junk`, `c_bom`, `u_greek`; `status3.sh` |
| S2 | A lone carriage return inside a `--` comment does **not** end it: in `-- set the answer:⟨CR⟩  put [] 2` and `put [] 1` on the next line, the answer is 1 | the same, 1 | holds: the meaning is Lean's | many editors show `put [] 2` on its own line, as code. A reviewer reads an answer of 2 | `c_cr_hides` |
| S3 | **Status -2 ("buffer capacity reached") cannot be seen.** The capacity is 2^28 elements of 8 bytes: 2 GiB, which is all the RAM of the RISC-V model and more than that of ARM and x86-64 (1 GiB). Memory runs out first: -1 | Lean has no capacity | `nano_theorem` assumes `NoCap`; `CompileOutcome` promises -2 | a status, a hypothesis and a clause for a case that no run on these machines reaches. (An argument from the sizes, not a Lean proof) | `status3.sh`: 300 MB of output, status -1 |
| S4 | A function that builds a list and takes no input is refused: `g : Nat → List UInt8 → List UInt8`. Nano takes a definition's first `List UInt8` for the program's input; the built one has to be called `Bytes` | accepts, `[65, 65, 65]` | nothing (refused) | two names for one type mean two things, and the refusal is silent (S1) | `own_list` |
| S5 | A definition **after `m`**, even unused, makes the whole text refused | accepts; `m []` is 1 | nothing (refused) | adding a harmless line at the end loses the program, silently | `after_m` |
| S6 | When the output does not fit its block, nano answers -3 and leaves the block alone | no notion of a block | the frozen `Spec` promises **nothing** then, not even that lack of memory is reported: `CompileCorrect` and `CompileRuns` both assume that the output fits. -2 and -3 are only in `CompileOutcome`, outside `Spec` | the caller cannot know the length before the run, so cannot know whether any promise of `Spec` applies to it | `status3.sh`: block 999 for 1000 bytes |
| S7 | Too little memory **and** too little room: only -1. With more memory, the same call then says -3. The length register holds 0 both times | | `CompileOutcome`: -1 whatever the program would do; -3 only with enough memory | two complaints come one run at a time, -3 comes after the whole work is done, and neither says how much would be enough | `status3.sh`: block 10, then 1 and 512 MB |
| S8 | `-1 % 251` compiles (`-1` is 2^64-1) and `18446744073709551616 + 5` is refused | `'D'` for the first, 5 for the second (the literal wraps) | holds for the first | a minus sign on an unsigned number goes through, a too large number does not | `n_neg`, `n_2p64` |

Proposals. S1: **repair in nano**, a status of its own for "refused". S2: **a refusal in nano** of a carriage return that no line feed follows (Lean refuses it outside comments). S3: allow, or drop -2 and say why. S4, S5: allow, with a message. S6: **repair in the specification**, move the clean stops into it. S7: allow; a length for -3 would help the caller.

Also: the shipped runner calls -3 "unknown status" (`Testing/nano/v2self/run/nanorun.c`): repair.

Tried and found nothing strange: an input of exactly 2^20 bytes; an output of exactly the block's length; the empty text and texts of blanks and comments (refused, as in Lean, which has no `m`); CRLF line ends and changed comments (the same code bytes); tabs, no-break spaces, form feeds, NUL and zero-width spaces (refused, Lean too); names that differ by case or a prime; `007`, `0x10`, `0b11`, `0o17`, `1_000`, `(300 : UInt64)`.

---

# Round two: the ten best

`run.sh` (about 50 seconds) shows these too; `Broken.lean` needs a built `Spec`.

State: branch `keep_round1_weird2`, 2026-12-31. No wrong compilation was found: wherever nano and Lean both gave an answer, it was the same. What is left is below, the most important first. "Spec" = the specification, the part that a reader has to trust.

| | What, in plain words | Shown by | Proposal |
|---|---|---|---|
| R1 | **Nobody has shown that the theorems' starting conditions can be met.** Every theorem says "for every machine state that is started correctly". No proof builds one such state for RISC-V, ARM or x86-64; if the conditions contradicted the machine's own, the theorems would be empty. The roadmap already lists this as "to add" | search of all Lean files; `Broken.lean`, `start_exists` (proved, but only on a toy machine: the common conditions do not contradict each other) | **repair in the specification**: one theorem per machine that builds such a state |
| R2 | **A compiler that always answers "out of memory" passes both theorems**, also the one about what happens when it runs. It only has to claim that every program needs more memory than the machine has | `Broken.lean`, `always_gives_up` (proved, on a toy machine) | **repair in the specification**, with A1 |
| R3 | **A text that is not a program (syntax error, wrong type) may be compiled into anything.** Both theorems speak only of texts that have a meaning. Nano does refuse such texts, but that is a separate theorem (`Main/JointAccept.lean`, whose wording still waits for approval) | `Broken.lean`, `no_meaning_any_code` (proved) | **repair in the specification**: "what is accepted has a meaning" |
| R4 | **A value that nobody uses is still computed.** `let k := <long loop>; put [] 1`: Lean answers 1 at once, nano runs the loop (200 million rounds: 33 s against 0.3 s), and if the loop builds a list, nano stops with "out of memory" where Lean answers | `skip_let` | allow, but say it; or nano drops unused `let`s |
| R5 | **`+ 1` on a new line belongs to the last branch only.** `let v := if c then 10 else 30` and below it `+ 1`, at any column: with `c` true, `v` is 10, not 11. The same after a `match`. Lean reads it so too | `dedent_if`, `dedent_match`, `dedent_let` | **a refusal in nano**: a line starting with an operator that is not indented past the branch it lands in |
| R6 | **A definition goes on into the next line even at the left margin.** `def k : UInt64 := g 5` and below it `- 1`: `k` is 4. Lean reads it so too | `col0_more`, `col0_more2`, `y_def_eats2` | **a refusal in nano**: no operator at column 0 |
| R7 | **Lean cannot check some programs that nano runs.** A recursion 3,000,000 deep: Lean's `#eval` crashes, nano answers (and the answer is the right one by arithmetic). The theorem covers it; testing against Lean does not reach it | `deep_crash` | allow |
| R8 | **An empty input still needs an address.** A caller who passes "no bytes" as (null, 0), or as a pointer into the work memory, is not "started correctly": the theorems say nothing | `Broken.lean`, `null_empty_input`, `empty_input_inside_work` (proved) | **repair in the specification**: ask this only of blocks that have bytes |
| R9 | **On "out of memory" the specification allows half an answer in the output** and any number in the length register. Nano leaves the output alone and reports length 0, but that statement is outside the frozen specification (`Nano/Main/CleanStop.lean`) | reading `CompileRuns` | **repair in the specification**: move "clean stop" into it |
| R10 | **The program's `m` may sit in a namespace**: nano compiles `namespace Fz1 … def m … end Fz1`, Lean has no `m` there, only `Fz1.m`. And the namespace name must hold a digit: `Fz1` passes, `Demo` is refused | `ns_main`; by hand | allow and say it, or refuse a namespace around `m` |

One more, small: the proposed x86-64 convention keeps only `rbx` and `rsp`, so the code cannot be called like a C function without a wrapper (it may destroy `rbp`, `r12` to `r14`). Said in the proposed Spec file itself (`Testing/x86/Spec/X86/Kraken.lean`): allow.

## What was tried and gave nothing
* 361 more odd texts (structures, enums, `Option`, pairs, growing lists, lists taken apart, loops, numbers, comments, names, layout): the same answer as Lean, or a refusal. 145 of them are in `programs2.txt`, run by `run.sh`. A new habit of nano shows only as a refusal: most `Buf` and `List UInt8` programs that reuse a value are refused.
* 19,000 texts with shuffled line breaks, comments and punctuation; nano accepted 4,900. Lean agreed on all it could answer (the rest: R7, R10).
* Two machines: the same programs on RISC-V and on x86-64 (about 2,600, the fuzzer's among them). Status and output agreed, and the least work memory on those where it was measured (about 200). Not done: AArch64.
* RISC-V with garbage in all memory and registers that the start conditions leave free, and work sizes from 0 up, odd ones too: nothing outside the work block and the output changed, kept registers were kept, no unaligned access (172 programs; an interpreter, not the proved model).
* The clauses of the theorems against each other (length 0, blocks that touch, blocks at the end of memory): no contradiction seen; R8 is what was found.

---

# Weird, but it follows from the theorem

For the owner to judge, one by one: **allowed**, **repair in nano**, or **repair in the specification**. State: green 9782088e, 2026-12-31. `run.sh` (12 seconds) shows them again; `programs.txt` holds 122 odd texts. Nano and Lean never differed: nano gave Lean's answer or refused.

## A. The specification allows it (nano does not do it)

| | What | Shown by | Proposal |
|---|---|---|---|
| A1 | **Any code at all is a "correct" compiler, if the compiler claims that it needs more memory than the machine has.** `memoryNeeded` comes from the compiler itself, and nothing in the specification bounds it. Nano's own number is the least size with which the run gets through: right, but circular, so a leak would only raise the number and no theorem would fail | `Broken.lean`, `any_code`, `any_code_loaded` (proved) | **repair**: a clause with a formula a reader can check, such as `memoryNeeded ≤ a + b * (most values alive at once)` |
| A2 | A compiler that refuses every program is "correct" | `Broken.lean`, `refuses_all` (proved) | allow, but say it; or a list of programs that must be accepted, as a theorem |
| A3 | If the output is longer than its block, the specification says nothing. (Then: the code wrote past the end and reported ok. **Repaired in nano**: status -3, round three, S6.) | `status3.sh` | specification: see S6 |
| A4 | An input over 1 MB: the theorem says nothing. Nano runs all the same, without a word; the three tries gave the right answer | by hand, 1,048,577 and 2,097,153 bytes | say "refused", or raise the bound |
| A5 | The theorem's end needs that at the return address **no memory exists**. A real computer has memory there, so taken literally no real start meets the conditions | `Broken.lean`, `real_return` (proved) | **repair**: "the first time it reaches the return address" |
| A6 | `nano_theorem` says of the status only that it is not -1. That it is 0 or 1 stands in another theorem (`endsWith_finishes`, CleanStop) | reading | put it into the main theorem |
| A7 | What was read stays in the work memory after the end, for whoever gets that memory next | `run.sh`: the input is still there | allow for nano; LeanBox has to clear it |
| A8 | Nothing about time. `slow.lean` counts to 2^64: accepted, 876 bytes of code, "finishes" after thousands of years | `slow.lean` | allow |
| A9 | If nano misread the text (`+` as `-`), code **and** meaning would be wrong together, and the theorem would still hold | reading (`FrontEndOk`) | known, the biggest open spot |

## B. Same answer as Lean, and still a trap

| | Text | Answer | Why | Proposal |
|---|---|---|---|---|
| B1 | `match c with \| .red => 1 \| gren => 2` (`gren` is a slip for `.green`) | 2 for **blue** too | an unknown name in a pattern is a new variable and fits everything | **a refusal in nano**: such a name where the type has cases |
| B2 | `match o with \| some v => v \| nome => 9`; `match b with \| flase => 1` | fits everything | the same | the same |
| B3 | `def limit := 5`, then `match a with \| limit => 1` | 1 for a = 200 | the pattern does not look at the definition | the same: refuse a pattern variable with the name of a definition |
| B4 | a loop with too little fuel: `f 3 x 0 []` on 5 bytes | 3 bytes, status "ok" | the case `0` returns what is there | allow; a program can say so itself |
| B5 | `rd x 1000000` behind the end of the input | 0 | `getD .. 0` | allow; a checked read with a proof is planned |
| B6 | `rd x 0 / 0`, `% 0`, `>>> 64`, `<<< 65` | 0, the number itself, not shifted, shifted by 1 | Lean's `UInt64` | allow |
| B7 | `0 - 1`, `len x - 1` for an empty input | 18446744073709551615 | wraps | allow |
| B8 | `put o 256` | the byte 0 | only the low byte is kept | allow, or refuse a constant above 255 |
| B9 | an empty output | status 1, not 0 | nano's own choice | allow, or 0 for both |
| B10 | `def g (a a : UInt64) := a`, `g 1 2` | 2 | the later name hides the earlier one | refuse in nano? Lean takes it |
| B11 | a comment with signs that turn the direction of writing | runs, but an editor may show it in another order | Lean takes it too | **a refusal in nano**: such signs anywhere |
| B12 | bytes in a comment that are no valid UTF-8 | accepted | Lean as well | refuse with B11 |

## Memory, measured
`cat` needs between 8 and 32 MB for an input of 1 MB, a sum by recursion between 32 and 64 MB (64 bytes for each byte). With less: status -1, and the output block is untouched.

## The owner's answers
* **A1: repair** (2026-12-31). The owner's idea: a known limit in the specification, and small programs have to work within a small one, such as 1 GB; it can grow later. Proposed form: named small programs, each with a theorem that `memoryNeeded` stays below 1 GB for every input up to `maxInput`. A limit for all programs alone does not close the hole: a program may truly need more, and then the compiler has to be allowed to say so.
* **A5: repair** (2026-12-31).
* The others: open.
