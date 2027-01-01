# The specification in plain English

For the owner, as a basis for writing the specification again in their own words. It describes what the theorems of nano **say**, not
how they are proved. Version: keep_round1_memory a596e65d6 (Lean 4.37, the next release). Names in `code` are today's Lean names.

## 1. The claim in one paragraph

Take any text that nano accepts (texts over 1 MiB are refused), and any input of at most 1 MiB. Start the machine code that nano makes of the text, with a proper
call. Then the code comes back to its caller, and exactly one of three things has happened:

1. the output block holds **the right answer**, and the status is 0;
2. the answer is longer than the output block: status -34, and the output block is untouched;
3. there was too little work memory: status -12, and the output block is untouched.

It never comes back with a wrong answer, and never fails to come back. "The right answer" is the value that Lean's logic gives to
`m input`, where `m` is the last function of the text. This is proved for RISC-V, ARM and x86-64.

(`nano_outcome_full_rv`, `_dm`, `_x86`. The headline `nano_theorem` is case 1 alone: enough memory, so the right answer. With the
release after the next, a fourth case comes: a `Nat` reached 2^64, status -75.)

"The machine code that nano makes" is, in the theorem, the value of a Lean function (`compileC`, `compileNano`, `compileNanoX86`): nano's own source text, read
as Lean. The program file that we really run, `B2.bin`, is what this function makes of its own source: same bytes, checked with every release.

## 2. The machine (`Spec/Top.lean`, `Spec/Machines.lean`)

- A **machine** (`Machine`) is: a type of states, a function `step` (one instruction, or "none" if it cannot go on), and a way to look at
  a state: program counter, registers by number, memory by address (`observe`, `MachineState`).
- It also says which register carries what (`RegisterMapping`), where its RAM begins and ends, which state of the processor we start
  from (`configured`), and what a return address must be a multiple of.
- **`RunsTo machine address s t`**: from `s`, step by step, the machine arrives at `address` for the first time, in state `t`.

| | RISC-V | ARM | x86-64 |
|---|---|---|---|
| model of the processor | Sail's RV64 model | DeepMind's model | Kraken |
| our file | `Spec/Riscv.lean`, `RiscvMachine.lean` | `Spec/ARM/DeepMind.lean` | `Testing/x86/Spec/X86/Kraken.lean` |
| RAM of a call | 0x80000000 to 0x100000000 | 0x80000000 to 0xC0000000 | 0x80000000 to 0xC0000000 |
| return address is a multiple of | 2 | 4 | 1 |
| extra, trusted in our file | the processor state we start from (`Cfg`) | page rights, no system calls | our decoder: bytes to Kraken's instructions |

## 3. A proper call (`Call`, `StartCorrect`, `LoaderMaps`)

The caller gives four blocks of memory: code, input, work memory, output. `StartCorrect` is the list of what must hold at the start:

- the code bytes lie at the program counter, the input bytes lie in the input block, and the input has at most 2^20 bytes;
- the registers hold what the calling convention says: return address, address and length of the input, start and end of the work
  memory, address and length of the output block;
- the code starts at a multiple of 4, the work memory at a multiple of 8;
- all four blocks lie in RAM and do not overlap; work and output memory exist;
- the return address lies in RAM and outside all four blocks.

On ARM and x86 also (`LoaderMaps`): the code may be executed, the other three blocks may be read and written.

## 4. What holds at the end (`EndsWith`, `StopsWith`)

`EndsWith` (a right answer): the machine has arrived at the return address; status 0; the answer lies at the start of the output block; the
length register holds its length; **no other memory has changed** but the work memory; the registers that the convention protects are
as before; the processor state is again as at the start.

`StopsWith status` (a stop that one can see): the same, but the status is the given one, the length is 0, and only work memory has changed.

`Finishes` is `EndsWith` a second time, under another name. One of the two can go.

## 5. Memory needed (`Spec/Alloc.lean`)

`memoryNeeded compiled input` is one number for each program and input: the smallest work memory that is always enough. The theorem
gives it exactly: with that much, no stop -12; with less, always the stop -12. It is not computed anywhere, only defined, by way of a small
interpreter for the program's tree (`Sem`) that counts the memory. So a reader who wants to know what the number is has to read that, too.

`CompileServes` stands beside it, so that "always stop" or "accept nothing" is no solution: four small programs (copy, upper case, sum, first
byte plus 6) are accepted, mean what they should, and need at most 64 KiB + 64 bytes for each input byte.

## 6. What a program means (`Main/Joint.lean`)

This is the link to Lean itself, in three steps:

1. **Text to terms** (`emitXs`): nano's reading rules turn the text into the same kind of terms that Lean works with: for each
   function its name, type and body.
2. **Terms to meaning** (con-leche, a separate project): it says what a Lean term means as a set. A **model** (`IsModel`) gives
   a set to every constant, so that all definitions hold.
3. **The statement** (`MainIs`): in every model, `m input` and the output list are the same set; and there is a model. Only one
   list can be it (`out_unique`).

The program uses a small **prelude** (`rd`, `len`, `put`, ...), written in Lean. `PreludeOk` says: it has a model, and it has the definitions
that nano uses.

**What is not proved:** that step 1 gives the same terms as Lean's own reader. It is tested on many programs, and can be checked for a
single program with `rfl` (Testing/rflcheck). So the reading rules below belong to the specification.

## 7. The reading rules, in the order in which they work

| file | what it says |
|---|---|
| `Lex2Spec`, `NlSpec` | cuts the text into words; a `let` may end with the line |
| `LaySpec` | Lean's rules about columns; it only refuses |
| `StrSpec` | constant texts, `puts o "text"` |
| `PropSpec` | `=`, `≤`, `∧`, `¬` in conditions, written as `==`, `<`, `&&`, `!` |
| `PipeSpec`, `OpSpec`, `ValSpec` | `x |> f`; `-a`, `UInt64.add a b`, `max`; a comparison as a value |
| `DotSpec`, `PrjSpec` | names with dots, `(f a).x`, `⟨a, b⟩` |
| `LstSpec`, `BldSpec`, `BytSpec` | functions that take a list apart or build one |
| `FunSpec`, `CtrSpec`, `DsSpec` | `fun`, equations, `match`, loops over a counter: all into one form |
| `AscSpec`, `NameSpec` | `(e : UInt64)`; names that Lean has already taken are refused |
| `TypSpec` | types of all names; structures, enums and `Option` become plain values |
| `ParSpec` | the grammar: words into a tree, with the type of every part |
| `NumSpec` | whether a plain number is a `Nat` or a `UInt64`; refuses where it is not sure |
| `ExprSpec` | the tree into Lean's terms (`emitXs`) |

`OwnSpec` (who may change a list in place) and `SemCore` (`Sem`) are not reading rules. The right answer is con-leche's and does not depend on them; they
enter the three machine theorems only through `memoryNeeded` (section 5).

## 8. What one has to trust

Lean's kernel; the three processor models and our files for them; con-leche's definition of meaning; the reading rules (section 7); the
assumption that a set theory as con-leche asks for it exists; and, when the program is started, that the caller really makes a proper
call. The RISC-V model brings 74 open functions of its own (Lean shows them as axioms). Not covered: time, caches, interrupts
during a call, other processor cores.

## 9. For the new version

**What can be left out.** Nothing in the three machine theorems uses these files; they belong to the first compiler: `Spec/Code`, `ArrCode`,
`Encode`, `Ty`, `Tree`, `Implements1`, `ARM/Sail`, and in `Riscv.lean` everything after `Cfg`. In `Alloc.lean` and `Loader.lean` only `CompileCorrect` and its loader
version are used, not the `..Weak`, `..Runs` and `..Reports` statements, `AllocSpec`, `Inside` and `OutOfMemory`. (Found with the list of all definitions that the
theorems reach, `Testing/scripts/headline_defs.txt`.) They can move out of `Spec/`, next to the old compiler.

**What can become one.** `Finishes` and `EndsWith`. `outputFlag` and `roomStatus` (-34 twice). Every statement exists with and without the
loader's conditions: one version with "the machine's own conditions on the start" is enough (`CompileOutcome` does it already).
`memoryNeeded` as a list of events with a peak: today every program reports a single event, so a plain number would do.

**How the old proofs reach the new text** (the adapter). One file, `Main/Adapter.lean`, and nothing else is proved again:

1. Your `Machine`s use the same states and the same `step`, under your names.
2. `yours.StartCorrect → ours.StartCorrect`: your conditions on the start give ours. The same for "enough memory".
3. `ours.EndsWith → yours.EndsWith`, and the same for the stops and for `MainIs`: our end gives yours.
4. From 1 to 3 and our theorem, yours follows in a few lines.

So the two texts need not be the same letter by letter. You may ask **more** at the start and promise **less** at the end than we do, and the adapter
still works. What would need new proofs: asking less at the start, promising more at the end, other registers, other status
numbers, another order of bytes.

The safest way is one section at a time: you write section 2, we prove the adapter for it, then section 3. A difference then
shows at once, as an adapter that cannot be proved, and not at the end.

The reading rules (section 7) are the long part, about 5,300 lines. For them the adapter is an equality: your function and ours give the same result
for every text. That is real work for each file, so it is worth starting with sections 2 to 6: about 600 lines today, much of it unused, and 280 more for x86.

LeanBox has its own pages in this style: `level/ONE.md` (x86, branch keep_round1_sandbox) and `Testing/restricted/READ_ME_FIRST.md` (RISC-V).
