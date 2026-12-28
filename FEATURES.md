<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What nano would need to compile this port directly

Measured on 2026-12-28 with two versions of nano: **green** (`d804fa4d`, its main line) and **enumall2** (`753a180c`, a development version with
structures, enumerations and `Bool`). nano was not changed.

**Short answer.** Today none of the port's 241 definitions compiles unchanged with green, and 3 with enumall2 (`Register`, `Obj`, `Syscall`:
plain enumerations). No single feature opens much: capability lookup alone, 53 definitions, touches 18 of the 20 features below, because the
type of the kernel state contains almost everything. Two things come first: **data with cases** (inductive types with fields,
`Option`, `Except`, and the state monad on top), and **a memory that stays between calls and is changed in place**, the owner's decision.
Capability lookup *rewritten* in nano's subset compiles today, runs on QEMU and is proved equal to the port's (part 4).

## 1. How it was measured

* **As it is.** Each definition, with everything it needs and in source order (namespace and `open` lines left out, so this favours nano),
  went through nano's compiler. It answers a refusal with an empty output; nano's own `Testing/trialexport/why.py` names the stage.
  Refused on enumall2: 238 (layout 146, lexer 57, resolver 17, names 9, desugarer or parser 9).
* **One change at a time**, on the 53 definitions of capability lookup, enumall2 (accepted, in order, before the first refusal):

| changed so far | accepted | next refused |
|---|--:|---|
| nothing | 0 of 53 | `abbrev Word := UInt64` |
| `abbrev` written out | 0 of 50 | `shiftL`: `Nat` as a value |
| `Nat` → `UInt64` | 5 of 50 | `PPtr (o : Obj)`: a type with a parameter |
| parameter dropped | 4 of 49 | `PPtr`: `deriving` after a structure |
| `deriving` dropped on structures | 7 of 49 | `UserContext`: `Vector Word 35` |
| registers left out | 6 of 47 | `LookupFailure`: constructors with fields |
| each such type a tag and words | 11 of 47 | `Notification`: `Option` in a field |
| `Option` a word (0 for none), finite maps left out | 15 of 47 | `TCB`: `UInt8` in a field |
| `UInt8` → `UInt64` | 26 of 47 | `Kernel`: `StateT KernelState (Except String)` |

  There the walk ends: most of the other 21 definitions are in the monad or read the memory.
* **Probes.** 34 programs of a few lines, one feature each, all accepted by Lean. green takes 2 (constants, bit fields by shift and mask),
  enumall2 8 (also structures as parameter, field, update, inside each other and as loop state; enumerations; `deriving` and `==` on them; `Bool`).
* **Counts.** Port: own use / use including what it needs, of 241. They come from a search in the text and from Lean's list of dependencies, so
  they are approximate. Haskell: a text search in 59 files, 5,908 lines of code (shared and RISC-V): places, or signatures (sig.) of 670.

## 2. The table, most needed first (by the port's use with dependencies)

"Needs in nano" is a judgement, helped by nano's `Testing/notes/FEATURE_BLOCKERS.md`. **FE**: front end and its proof. **CG**: also the
code generator and its proof. **SPEC**: a change of `Spec/`. **MEM**: the owner's memory decision. "refused" means by both versions.

| feature | port | Haskell | nano today | by hand in today's nano, and the cost | needs in nano |
|---|--:|--:|---|---|---|
| namespaces, dotted names (`ps.insert`), several files | 241 | 483 imports | refused | one flat file, long names, made by a script; no cost at run time. nano also refuses harmless names whose hash is taken (`testBit`) | FE |
| `abbrev` | 6 / 211 | 25 | refused | written out; none | FE |
| `Nat` as a value | 46 / 197 | 102 sig. (`Int`) | refused; only as a loop's counter | `UInt64`; none at run time, but each proof must show that nothing overflows | FE + SPEC question (what happens at 2^64) |
| `deriving` / `==` on types with fields | 22 / 191 | 64 | enumerations only (enumall2) | one comparison function for each type, about 1 line per field | FE |
| structures | 102 / 185 | 66 `data` | green refuses; enumall2 yes, **at most 20 words per parameter** (measured) | as many `UInt64` parameters; lookup needs 5 | there, except the 20 words. A `TCB` is about 55 words, 90 with registers: it must be in memory, not a value |
| type with a parameter that is only a label (`PPtr .TCB`) | 98 / 178 | every `PPtr` | refused | a word; none at run time. Mixing up a thread and an endpoint is no longer a type error | FE (erase it) |
| **inductive types with fields** (capabilities, objects, thread states) | 73 / 164 | 133 `case` | refused | a tag and words, `if tag == ..`. A wrong field can be read without an error. Lookup: 29 lines instead of 25 | FE + CG without recursion (tag and slots, no heap) |
| `UInt8` | 29 / 147 | priorities, domains | only in the byte lists | `UInt64` and a mask; 1 instruction | CG, small |
| lists of pointers (queues) | 24 / 146 | 85 sig. | refused, except bytes | a chain through the objects, as the port's ready queues have it. Much harder to prove: 265 lines for one enqueue (`PROOFS.md`) | MEM; fixed small lists FE |
| fixed array in a record (`Vector`, registers) | 4 / 144 | 33 (with maps) | refused | 35 words in the memory | MEM |
| `Option` | 30 / 140 | 212 (`Just`, `Nothing`) | refused | 0 for none (pointers), else a flag | as inductive types with fields |
| **the object heap**: a finite map that is changed | 25 / 130 | 61 | refused; `Buf` (an array of words) as value, enumall2 also in a pair, **not in a structure** | one `Buf`, objects at fixed offsets; each field access is an offset. Fast (one load or store) | **MEM** |
| **state monad, `do`, `Except`** | 125 / 130 | 391 sig., 438 `do` | refused | state passed by hand, an error flag tested after each call: about 1 more line per call that can fail | FE (inline bind, one copy per type) after `Except`, polymorphism and functions as arguments |
| functions as arguments (`mapM`, `when`, `fun`) | 59 / 122 | 20 sig., 159 `\`, 128 `when`/`unless`, 122 `mapM`.. | refused | a loop for each use, 3 to 5 lines | FE if every such function is known at the call, as here; real closures: CG + MEM |
| `String` (texts of `fail`) | 29 / 117 | 181 (`fail`, `assert`, `error`) | refused | a number; none | FE (texts erased to numbers) |
| polymorphism | 15 / 116 | 58 sig. | refused | a copy per type: `getObject` 4 times | FE (copies) |
| type classes | 16 / 89 | 1 class, 14 instances | refused | as polymorphism | FE (chosen at compile time) |
| structure update | 33 / 89 | 279 (with building) | enumall2: yes | one store in the `Buf` | there |
| plain enumerations | 16 / 46 | in the 66 | enumall2: yes | numbers | there |
| `match` on two values | 3 / 21 | few | words only, not constructors | nested `if` | FE |
| recursion by a measure (`termination_by`) | 1 / 11 | Haskell has no such line | refused | a counter with a bound (64 levels in lookup); a proof that it is enough | FE |

**Not features of the language, but needed for a kernel** (counted by reading, not by the tool):

| | nano today | in this port | needs |
|---|---|---|---|
| state that stays between calls | none: `m` maps the input's bytes to the output's bytes | the C part keeps a pointer to the Lean state | **MEM + SPEC**: the theorem is about one run from fresh memory. Today: the state in the input and the output. Measured: 63 instructions per byte to read and write it, so **4.1 million per kernel entry for 64 KiB** (Lean's own C output: about 78,000 for the whole entry) |
| record as the loop's state | enumall2: yes | – | there |
| bit fields | yes, `>>>` and `&&&` | not used, capabilities are structures | nothing; Haskell: 204 places |
| device access (36 `doMachineOp`) | none | timer in `qemu/glue.c` | SPEC: a load or store that is an event, not memory. Or stays outside |
| interrupts, trap entry, page tables, `csr` | none | `qemu/start.S` | stays outside, in assembly, as in seL4. nano's code needs a calling convention and a stack bound it can state |
| size limits | 2,048 definitions; 250 words per definition | 241 definitions | enough for the slice; the whole model should fit in number, not checked |

What the kernel would need from the memory, only as facts: words at computed addresses; change in place; the state stays from one call to the next;
no allocation in the kernel; objects of different sizes in one region (a TCB contains capability slots, so two pointers can point into one object).

Two more points from using nano for lookup:

* **Work memory.** A 32-byte answer needs more than 16 MiB: 16 MiB fails, 32 MiB works, most likely because each output buffer reserves its full
  size. Too much for a kernel's memory. MEM.
* **Refusals have no reason.** nano writes nothing; finding out that the name `shr` and `(1 <<< k) - 1` were refused took most of the time for
  `Bytes/Lookup.lean`. `why.py` names the stage, not the line. FE.

## 3. A way of growing

Features do not add up evenly. In the order that opens most at each step, definitions of the port with everything they need covered (names and files
given): `Nat` 13, `abbrev` 26, `UInt8` 37, enumerations 44, lists 47, functions as arguments 49, `deriving` 50, structures 55, labels 64, inductive
types with fields 88, `Option` 92, arrays 97, monad 104, finite map 111, polymorphism 115, `String` 139, classes 150, structure update 215, two-value
`match` 230, measure 241. So nearly everything is needed before the kernel's own functions compile. The steps below therefore cut differently: by function.

| step | definitions | new features for it | still written differently from the Haskell |
|---|--:|---|---|
| **1. lookup of a slot** (`resolveAddressBits`), function text unchanged, state cut down to what it reads | 34 functions (19 more are types) | names and files, `abbrev`, `Nat`, labels, inductive types with fields, `Option`, `Except` + monad, polymorphism with `getObject`'s class, measure; and a memory to *read*. Not needed if the state is cut down: lists, arrays, `UInt8`, derived `==` | the state type; `getObject` reads a layout, not a map; `Int` is bounded; the array of capabilities by offset; the texts of errors |
| **1b. all of `lookupCap`** | + 6 | none | as 1 |
| **2. endpoints** (`sendIPC`, `receiveIPC`) | + 95 | **memory that is written**, structure update, enumerations, `UInt8`, derived `==`, `match` on two values, `mapM` with known functions, the queue as a list | the queue: a Haskell list, in memory a chain (l4v's C has this too, and proves it); registers as an array |
| **3. scheduler** (`schedule`) | + 18 | none; bit operations are there | two bitmaps and 256 queues as arrays instead of functions or maps |
| **4. the slice** (`callKernel`) | + 51 | none in the language; **state between calls** | `callKernel` gets the event from assembly; no laziness; device access outside |

After step 2 the language is nearly complete for this kernel; what is left is quantity. The full Haskell model adds arrays, sets (`Data.Set`) and page
tables; no other new *kind* of feature was found in the search, but it was only a text search.

**The smallest useful set** is step 1. Without a memory decision it can be tried with the state in the input, as in part 4: inductive types with fields,
`Option`, `Except` and the monad, `Nat`, and the cheap ones (`abbrev`, labels, names). All of that is front end or tag-and-slots code.

**Which stage first?** Inductive types with fields: `Option`, `Except`, the monad and capabilities all wait for them.

## 4. Capability lookup in today's nano

* `Bytes/Lookup.lean`, 29 lines without comments, against about 25 in the port: compiles with green and enumall2, 4,216 bytes of code. On QEMU it gives
  the port's answer on 400 random capability spaces, 3,847 instructions per lookup, most of them for reading words byte by byte (`test.sh`).
* **Proved:** `BytesLookup.lookup_bytes_eq` (`Proofs/LookupBytes.lean`, 146 lines): for every input whose CNodes are those of a kernel state, 1 to 64 bits and
  slots at positions 16 mod 32, the program's output is the answer of `resolveAddressBits`. The proof is about the text read as Lean, with the
  port's own `rd`, `put`, `len` (`Bytes/Prelude.lean`). That nano's code computes this text is nano's theorem, not joined to this one here.
* While stating it, a bug came out that the 400 tests had not found: `len x < p + 32` overflows for a pointer near 2^64. Fixed.
* `Bytes/LookupRecords.lean`, 52 lines, the same with structures and enumerations: only enumall2 takes it, 7,152 bytes of code, 4,215 instructions, the
  same 400 answers in nano's interpreter (`nano/records.sh`; tested, not proved). It reads much more like the Haskell; the lines are the types.
* Changed by hand in both: a counter for the recursion, tags for the constructors, numbers for the errors, `UInt64` for `Int`, reading by position,
  no monad (after each step an `if`).

## 5. Open

* nano's optional checker (`Testing/trialexport`, Lean reads the program and writes nano text) might take some forms its front end refuses. Not
  measured: at `753a180c` it does not build here (`TextFast.lean`, errors from line 195 on).
* Nothing was tried for steps 2 to 4; "new features" there is the detector's list, and sizes in days are not given.
