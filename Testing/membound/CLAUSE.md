# Proposed clause: nano serves a list of named programs

**Old:** nothing. `Spec/Alloc.lean` says what `memoryNeeded` is and nothing about how large it may be; a compiler that
accepts no program, or reports 2^64 bytes for every one, satisfies `CompileCorrect`.

**New:** the lines below, at the end of `Spec/Alloc.lean` (`Clause.lean` is the same lines, compiled against Spec alone).
`compileC` satisfies it: `compileC_serves : CompileServes compileC SrcC.mk` (`Proposal.lean`, no hypothesis).

| line of Spec | what it says |
|---|---|
| `structure NamedProgram where` | A program the compiler has to serve. |
| `  text : String` | Its source text, as written. |
| `  meaning : List UInt8 → List UInt8` | What it computes, in plain Lean. |
| `def copyProgram` … `meaning input := input` | The first returns its input. |
| `def upperProgram` … `input.map fun b => if 97 ≤ b ∧ b ≤ 122 then b - 32 else b` | The second makes ASCII letters upper case. |
| `def sumProgram` … `[input.foldl (· + ·) 0]` | The third returns the sum of the bytes modulo 256. |
| `def firstPlusSixProgram` … `[input.headD 0 + 6]` | The fourth returns the first byte (0 if none) plus 6. |
| `def named : List NamedProgram := [...]` | These four are the list; it can grow. |
| `def memoryRoom (inputLength : Nat) : Nat := 65536 + 64 * inputLength` | 64 KiB and 64 bytes per input byte is enough room (67 MB at the largest input). |
| `def CompileServes … (compile …) (ofText : List UInt8 → P) : Prop :=` | A compiler, and the way a text becomes its source program, serve the list if for each program: |
| `  ∀ p ∈ named,` | (each one) |
| `    (∀ input, … Program.run (ofText p.text.toUTF8.toList) input = some (p.meaning input)) ∧` | the text means what is written beside it, |
| `    ∃ compiled, compile (ofText p.text.toUTF8.toList) = some compiled ∧` | the compiler accepts it, |
| `      ∀ input, … memoryNeeded compiled input ≤ memoryRoom input.length` | and the compiled program needs at most that room, on every input up to `maxInput`. |

With `CompileCorrect` this gives: on a machine with that much work memory, each named program ends with its answer
(`End.lean` shows it on RISC-V, with 1 GiB, start state included).

## What it does not cover

- Only `compileC` (RISC-V) is proved to satisfy it. `compileNano` (ARM) and the x86-64 compiler accept a text when their
  own translator's output is not empty; that needs a run of the translator in the kernel, which is not done. Nano has the
  one direction only: what they accept, C accepts (`Main/JointAccept.lean`). The memory bound carries over to them,
  since all use `spaceC`; acceptance does not.
- Only these four programs.
