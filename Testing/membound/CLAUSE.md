# Proposed clause: nano serves a list of named programs

**Old:** nothing. `Spec/Alloc.lean` says what `memoryNeeded` is and nothing about how large it may be; a compiler that
accepts no program, or reports 2^64 bytes for every one, satisfies `CompileCorrect`.

**New:** the lines below, at the end of `Spec/Alloc.lean` (`Clause.lean` is the same lines, compiled against Spec alone).
All three compilers satisfy it, no hypothesis: `compileC_serves` (`OnRv.lean`), `compileNano_serves` (`OnArm.lean`,
AArch64), `compileNanoX86_serves` (`OnX86.lean`, x86-64).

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

With `CompileCorrect` this gives: on a machine with `memoryRoom` of work memory, each named program ends with its answer.
`compileC_ends`, `compileNano_ends`, `compileNanoX86_ends` show it on the three models, start state included.

A wrong meaning beside a text is refused: `wrong_refused` (upper-case text, identity written beside it).

## What it does not cover

Only these four programs. Kraken's x86-64 model is about to be updated; `OnX86.lean` is kept apart.
