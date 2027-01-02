# The input's size comes from the caller

**Built** on the branch with the block layout and `Nat`; the owner, 2027-01-01: "choose per run the max input". The runners take the longest input as an argument (`nanorun`: the fifth, the shims: the second), 1 MiB if not given.

The plan as the owner saw it: Read and tried on 5afd23403, 2027-01-01. **M** = measured or tried, **E** = estimate.

**Short answer.** The caller gives the input's size already: `call.inputLength`, and the same number in a register, as for output and memory. Only one line stops inputs over 1 MiB. It can go to the size of a register.
What limits an input then is the machine: the input must lie in its RAM beside the code, the output and the work memory. Nano's main theorems keep their wording. **One repair in the compiler must come with it**: it takes texts over 1 MiB today, and no theorem covers them.

## 1. The sentence in Spec

`Spec/Top.lean`, now:

    /-- the longest input the theorems speak about, in bytes; may be raised -/
    def maxInput : Nat := 2 ^ 20
    ...
    inputSmall : input.length ≤ maxInput

new (`maxInput` is gone):

    /-- the length fits its register; `inRam` below says that the whole input lies in the machine's RAM -/
    inputSmall : input.length < 2 ^ 64

`Spec/Alloc.lean`, in `CompileServes` (the four named programs that every compiler must serve), twice:

    now:   ∀ input, input.length ≤ maxInput → ..
    new:   ∀ input, input.length ≤ 2 ^ 20 → ..

The second says the same as today. It needs a number of its own: "64 KiB and 64 bytes for each input byte are enough" cannot hold for every length, since a list ends at 2^28 numbers.

## 2. Which fixed limits remain

| limit | value | why |
|---|---|---|
| register | below 2^64 | the length is passed in one. True by itself on our three machines; the joint theorem speaks of any machine and needs it said (M: without the line `Main/Joint.lean` fails) |
| RAM of the machine | RISC-V 2 GiB, ARM and x86-64 1 GiB, for everything together | `inRam`, in Spec already. Each processor's own number |
| a list that the program builds | 2^28 numbers | `NoCap`. Stays. With enough memory it is never reached (`NeverFull`: proved up to 1 MiB of input today, in the trial for any input that fits) |
| a text to compile | 1 MiB | stays for now, as you said. Raising it is a job of its own: the proofs of the lexer and the parser count on it (fewer than 2^24 words, sizes of tables); not measured yet |

A program that only reads can use nearly the whole RAM. One that copies its input into a list needs 8 bytes for each byte, and up to 32 while the list grows: about 32 MiB of input in 1 GiB (E).

## 3. The proofs

The number 2^20 stands in many files, but mostly it means something else: the longest text to compile, the widest value of a type, bits of an instruction. **The input's limit is used in 9 proof files**, and there only to conclude "the length fits in 64 bits":
`RunsShift`, `RunsDef`, `HostOk` (Nano/Run), `MainConvF` (Nano/SelfHost/Bridge), `Compile`, `CleanStop`, `NeverFull` (Nano/Main), `Joint`, `CleanStop` (Main).

**Tried (M):** copies of these files and of Spec outside the tree, with the new line, and the three processors' main theorems on top. All pass; 15 lines change, no proof gets longer. This is a trial, not a build: files that do not name the limit were not checked again.

Beside them: the tests `startwitness`, `membound`, `trialexport`, `nattrial` and one x86-64 example (about 20 files, mostly one word each; E: half a day). One number theorem in `nattrial` really uses 2^20, so the Nat branch has to look at it.

## 4. The compiler itself

**What happens today (M):** the compiled compiler, run on a text of 1 MiB and 1 byte or of 4 MiB, compiles it. `compile` in the theorems says "none" there. Today the input limit hides this, and the runner `nanorun` stops such a text. Without the limit, somebody would get code that no theorem speaks of.

**Repair:** the compiler looks at the length first and refuses.

    def m (x : List UInt8) : List UInt8 := if len x < 1048577 then (as today) else []

(Built in the layout check `l10`, which every driver runs first: the same answer, and no driver changes. `LaySpec.l10_small`, `compileC_mC`.)

Then the theorem about the compiler compiled by itself covers **every** text that fits in memory: the code that `compile` gives, or a refusal. Cost: a few dozen bytes, everything generated anew, all processors built once (E: 100 lines of proof, one day with the builds). `OpSpec` and the language do not change.

**Order:** both in one version, never the new line alone. nat4 changes two of the nine files and is built anew anyway, so this fits on top of it or into it.

## 5. Does the code cope with long inputs?

Tried with a runner without its own limit, RISC-V (M): a program that sums its input is right on 1, 64 and 512 MiB; one that copies it is right on 16 MiB. ARM and x86-64 not tried. `nanorun` and the three start programs for real processors have 1 MiB built in; they have to take the size from the caller too.

**Tests to add:** lengths around 2^20, 2^24 and 2^28 on three targets; an input that ends exactly at the end of the RAM; too little memory with a long input; a text of 2^20 and of 2^20 + 1 bytes; planted mistakes: a length cut to 32 bits, the compiler's check off by one.

## The decision

2027-01-02: the coordinator showed the owner both changes word for word and passes on a yes: `Spec/Top.lean` (`maxInput` gone, `inputSmall : input.length < 2 ^ 64` with its comment), `Spec/Alloc.lean` (`2 ^ 20` twice), `Spec/FROZEN.sha256`.
Exactly these lines, nothing else in `Spec/`. They go into a release after nat4, with a full gate.

## Later: the sentence on how much memory is enough, beyond 1 MiB

`CompileServes` (`Spec/Alloc.lean`) says for four named programs: up to 2^20 bytes of input the answer is right, and 64 KiB and 64 bytes for each input byte are enough. What a longer limit takes (read in the proofs, NOT tried):

* **The formula has room.** Proved is 2631 + 40 bytes for each input byte (`copy_space`, `upper_space`), less than the 64 promised. It need not change.
* **Below 2^24 bytes (2^23, 8 MiB): small.** The number stands in `Testing/membound` (Mean, Space, Serve), mostly as a hypothesis that is handed on; the only other limit met is `few : n < 2 ^ 24` in Push.lean. E: half a day with the builds.
* **Up to 2^28 - 1 bytes: a day or two (E).** `few` has to become the capacity of a list. At 2^28 numbers a list ends (`NoCap`), so copy and upper cannot be served much beyond: no sentence of this form holds for every length.
* **The end-to-end tests stay smaller.** `Ends` in Serve.lean builds a start state in 2^30 bytes of RAM with exactly 64 bytes for each input byte: that needs fewer than about 2^24 bytes of input. They keep a number of their own.
* **Spec:** the number twice in `Spec/Alloc.lean`, and its FROZEN line. So it needs the owner's yes to the new text.
