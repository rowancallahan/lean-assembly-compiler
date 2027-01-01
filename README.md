# lean-assembly-compiler

> **Trust note:** the theorems are relative to machine models (Sail RISC-V, DeepMind ARM, and for the opt-in x86-64
> theorem Kraken's x86-64 semantics through a proposed Spec file pending owner review) turned into Lean by tools
> that are partly experimental. Read [Testing/notes/TRUST.md](Testing/notes/TRUST.md) and
> [Testing/TRUST.md](Testing/TRUST.md) before citing a result.
>
> **Removed pieces** (compiler #1, Sail ARM, `Legacy/`, spikes, generated dumps) and how to recover each:
> [Testing/notes/ARCHIVE.md](Testing/notes/ARCHIVE.md).

**nano**: a strict subset of Lean 4 (toolchain 4.37.0), and C, a compiler for it written in that subset, which
compiles itself (B2 = B3 byte for byte). C is proved correct against Sail RISC-V (RV64) and DeepMind AArch64, and, as an
opt-in build, a native x86-64 back end against Kraken's x86-64 model (`nano_theorem_x86`); the emitted program is given a meaning in con-leche's set-theoretic models of Lean: in every one of them (`IsModel`) the program means this output.

| Folder | Contents |
|---|---|
| `Spec/` | what is proved: byte encodings, machines, `CompileCorrect` / `CompileRuns` (frozen: `Spec/FROZEN.sha256`) |
| `Nano/` | the compiler C (one folder per stage, source and proof together) and the support it builds on; `Nano/README.md` |
| `bridge/` | separate Lake package: nano's `Ev` ↔ con-leche's sets (the model side of the headline); `bridge/README.md` |
| `Arm/` | AArch64 on DeepMind's model (`apc/`); `Arm/README.md` |
| `Main/` | the headline theorems (`Joint.lean`, `JointLean.lean`, `JointCloseDM.lean`, `JointCloseRV.lean` (built by the root package), opt-in `JointCloseX86.lean`); `Main/README.md` |
| `Testing/` | gates and scripts (`scripts/main_checks.sh`), the self-compile fixpoint (`nano/v2self/`), notes, the opt-in x86-64 proofs and proposed Spec file (`x86/`) |

## MAP: how the headline theorem flows through the folders

`Joint.nano_theorem` (Main/Joint.lean) says: if `emitXs src = .ok o` and the prelude fact `Close.PreludeOk` holds, there
is a con-leche model `S` of the emitted program such that for every compiled run that starts correctly (`StartCorrect`),
has enough work memory, computes no `Nat` of 2^64 or more (`NoBig`; asked only of a program that adds or multiplies `Nat`s) and does not hit the capacity (`NoCap`; not assumed by the theorems for the three machines, where it is proved) there is an output `out` with: main denotes `out` in `S`,
and, **if `out` fits the output block** (`out.length ≤ call.outputLength`), the machine finishes with `out` there
(`Finishes`). If `out` does not fit, the theorem says nothing about the machine run (Main/Joint.lean:318-319).

What the statement does not give by itself:
* The machine's correctness is the hypothesis `H : CompileCorrect machine compile`. Lean files apply the theorem to ARM
  (`JointCloseDM.nano_theorem_dm`) and x86-64 (`JointCloseX86.nano_theorem_x86`). For RISC-V, `C_correctLO` is proved in
  the root package and `nano_theorem` in `Main/`; no Lean file applies one to the other (the reader joins them).
* `PreludeOk` (the prelude has a model, and a test on it says yes) is a hypothesis, not a Lean theorem: it is established by
  running `Testing/denotes_real/check_preludeok437.sh` (con-leche accepts the fixed prelude; `preludeOk_of_accepted`).
* `V` is any `[SetTheory V]`; no instance exists in con-leche or here, so no headline is instantiated at a concrete `V`.
* The statement ends when the run arrives at the return address for the first time (`RunsTo`, Spec/Top.lean). The caller's code may
  be there (`returnOutside`: the address lies in none of the call's blocks); what it does next is the caller's business.

1. **Statement words.** `Spec/` (machines, `StartCorrect`, `CompileCorrect`, `memoryNeeded`); `Nano/Expr/ExprSpec.lean`
   (`emitXs`), `Nano/Expr/Entry.lean` (`NoCap` → `Nano/Main/SemCore.lean` `Sem`), `Nano/Expr/EntrySrc.lean`
   (`Finishes`); `bridge/Bridge/Close/Every.lean` (`progDecls`); `Main/Joint.lean` (`Consts`, `MainIs`, `PreludeOk`).
   Old and new wording side by side, and what to read in con-leche: Testing/notes/conleche/STATEMENT.md.
   Full list with file:line: Testing/notes/TRUST.md.
2. **Front end, source → Expr → `Ev`.** `Nano/Lexer` → `Nano/Parser` (`ParSpec`, layers ParRun/ParInv) →
   `Nano/Ownership` → `Nano/Expr` (`emitXs`, `Ev`, `eval_emit`: the emitted Expr evaluates as `Sem` says).
3. **Back end, `Ev` → machine run.** `Nano/Codegen` (Gen's words) → `Nano/Run` (Gen's code on the J machine, then a
   target) → `Nano/Main` (`C_correct_on`). RISC-V: `Nano/Main/RvTop.lean` `C_correctLO` (+ `Nano/Base/Riscv` step lemmas,
   root package with the Sail RV model). ARM: `Arm/apc/Blocks/ArmDMRelease.lean` `C_correct_native_release_armDM`,
   plugged in by `Main/JointCloseDM.lean`. x86-64 (opt-in, Kraken): translator `Testing/x86/X86K/JX86.lean`, release theorem
   `X86K.C_correct_release_x86K` (`Testing/x86/X86K/XRelease.lean`), plugged in by `Main/JointCloseX86.lean`.
4. **Model side, `Ev` → the value in a model.** `bridge/Bridge/Real` (`tr`, `encL`, the typing engine) → `bridge/Bridge/Gen`
   (records of a program) → `bridge/Bridge/Close` (`close_prog`: one prelude acceptance, no per-program checker run).
5. **Self-hosting.** `Nano/SelfHost` (generated certificate `Cert.sem_C` + source link), `Nano/Main/REVIEW.lean` (the
   RISC-V and self-compilation theorems, axioms pinned by `Testing/scripts/review_axioms.txt`).

## Where the running code is

Kinds used in every README map: **code** (definitions that run or are compiled: the compiler C, nano programs, the
runtime), **spec** (statement-level reference definitions: `Spec/`, the grammars, `Sem`, `Ev`, `emitXs`, `tr`),
**proof**, **generated** (never edit; `Testing/scripts/generated.py`), **test**. To work on the compiler you only need
the code files below; none of them imports a proof module.

The compiler C (the self-hosted program, written in the nano subset; pipeline order):

| stage | file | entry |
|---|---|---|
| prelude: bytes, buffers | `Nano/Main/Prelude.lean` | `rd`, `len`, `put`, `Buf`, `bnew`, `bget`, `bset`, `bpush` |
| stage-chaining helpers | `Nano/Main/Chain.lean` | `q0`, constants |
| layout check (the driver's gate) | `Nano/Lexer/Lay.lean` | `l10` |
| lexer | `Nano/Lexer/Lex2.lean` | `s10` |
| desugar | `Nano/Lexer/Dsg.lean` | `t10` |
| parser | `Nano/Parser/Par1.lean` | `y16` |
| numerals | `Nano/Parser/NumC.lean` | `u10` |
| ownership check | `Nano/Ownership/Own.lean` | `o41` |
| code generator (RISC-V / J words) | `Nano/Codegen/Gen.lean` | `g41` |
| native AArch64 generator | `Nano/Codegen/GenArm.lean` | `a31` (the native compiler GA_arm) |
| J → AArch64 translator (proved in the native ARM release theorem) | `Nano/Codegen/JArm.lean`, `JArmTop.lean` | `e64` |
| J → x86-64 translator (opt-in back end) | `Testing/x86/X86K/JX86.lean`, `JX86Top.lean` | `e124`, `e126` |
| rv2arm translator (RISC-V words → AArch64) | `Testing/nano/v2self/arm/rv2arm.lean` (→ generated `Nano/SelfHost/CertArm/Src.lean`) | `RA.m` |
| driver `m x = if l10 x == 1 then g41 x (o41 (u10 (y16 (t10 (s10 x))))) else []` | generated into `Testing/nano/v2self/self_S.lean` by `build_self_S.py` | `C.m` |

Other running code: the Expr emitter E and decoder D in nano (`Nano/Expr/Emit.lean`, `Dec.lean`); the older v2 small
back end (`Nano/Base/V2/{Lang,Gen}.lean`); the trusted bootstrap prelude (`Testing/nano/v2self/boot/BootPrelude.lean`);
C as one file (`Testing/nano/v2self/self_S.lean`, generated) and its binaries (`Testing/nano/v2self/B2.bin`,
`native_arm/GA_arm.bin`); the runtime shim and runner (`Testing/nano/v2self/run/`: `nanorun.c`, `shim/` with `shim_rv.c`, `shim_arm.c`, `shim_x86.c`); the operator and comparison tables `Nano/Base/OpTab.lean`, `CmpTab.lean` (spec: read by `Sem` (`Nano/Main/SemCore.lean` `binop`, `ev`), by `emitXs` (`Nano/Expr/ExprSpec.lean`) and by the back-end proofs; the parser spec `ParSpec.opInfo` is its own literal table, proved to agree with it by `MainTyP.opInfo_tab`; C's `Gen` emits its own encodings).
Scripts: `Testing/scripts/` (gates), `Testing/nano/v2self/**` (fixpoint, generators, fuzzers, cross checks: 81 of the
171 Python/shell files; 11,821 lines of scripts in all; `git ls-files '*.py' '*.sh'`, 2026-12-10).

| kind | files | lines |
|---|--:|--:|
| code | 20 | 6,884 |
| spec | 31 | 4,523 |
| proof | 634 | 146,752 |
| generated | 195 | 18,916 |
| test | 167 | 12,891 |
| total (Lean) | 1,047 | 189,966 |

The table is the count at green @ afd07e0a (2026-12-10); the per-kind split was not re-measured. Total now
(`git ls-files '*.lean'`, keep_round1_fixdocs): 1,051 files, 190,155 lines (Nano 582 / 123,442, bridge 219 / 43,063,
Testing 191 / 16,941, Arm 40 / 4,849, Spec 14 / 1,208, Main 5 / 652).

## Writing types on `let`
nano refuses some valid Lean programs where it can't be sure whether Lean reads a number as `Nat` or `UInt64`
(`Testing/notes/NUM_RULE.md`). A program that Lean accepts and nano refuses often only needs a type on a `let`:

| refused | write |
|---|---|
| `let s := if a == b then 0 else 1; b + s` | `let s : UInt64 := if a == b then 0 else 1; b + s` |
| `let k := 5; a + k` | `let k : UInt64 := 5; a + k` |
| `let u := (match a with \| 0 => b \| _ => 7); u + 1` | `let u : UInt64 := (match a with \| 0 => b \| _ => 7); u + 1` |
| `let z : UInt64 := let y : UInt64 := a + 1; y * 2; z + b` | `let y : UInt64 := a + 1; let z : UInt64 := y * 2; z + b` |
| `let v : UInt64 := match b + 1 with \| 1 => b \| _ => a; v` | `let s : UInt64 := b + 1; let v : UInt64 := match s with \| 1 => b \| _ => a; v` |

The last line: a `match` on an operator with a plain number in it (`b + 1`) needs its own typed `let`, even though `v` has a type.
Without it, nano refuses the program. Lean does too if `v` is compared later, as in `1 < v`: it does the `match` only after the `1` in `b + 1` has its type,
and when it reaches `1 < v`, the value of `v` is still open ("typeclass instance problem is stuck").

## Structures with buffers: read before you write
A field may be a `UInt64`, a `Buf`, a `List UInt8`, an enum or another structure. A write to a buffer in a field happens in place, so nano refuses a program that still reads the old
buffer after the write, also inside one `{ … }`. Reading one structure as often as you like is fine (`rdo o 0 + rdo o 1`), also under a second name if the structure is a parameter that the definition only reads. Refused, with a way to write it:

| refused | write |
|---|---|
| `{ o with buf := bpush o.buf 1, n := bsize o.buf }` | `let k := bsize o.buf; { o with buf := bpush o.buf 1, n := k }` |
| `let q : O := { o with n := 3 }; let c := bset q.buf 0 1; bget c 0 + rdo o 9`: writes under one name, reads under the other | `let k := rdo o 9; let c := bset o.buf 0 1; bget c 0 + k` |
| in the definition that made `o`: `let q : O := { o with n := 3 }; rdo q 9 + rdo o 9` | `rdo { o with n := 3 } 9 + rdo o 9`, or do it in a definition with the parameter `o : O` |

A structure whose only field is a `List UInt8` is refused: nano would take it for the program's input or output.

A value that leaves out a `Buf` or `List UInt8` of its type is refused: `none : Option O` when `O` has a buffer, or a constructor without one beside a constructor that has one.
nano has no list to put in the empty place. Write a structure with the list and a number that says whether it counts.

## Lists: the input and lists that the program builds
`rd`, `len` and `len'` read both. nano keeps them apart, Lean does not: the first `List UInt8` of a definition is the program's input. **For a list that the program builds write `Bytes`:** `def last (o : Bytes) : UInt64 := rd o (len o - 1)`.
`Bytes` is `List UInt8` under another name; behind the input either word will do. A definition that gets the input in one place and a built list in another is refused: write it twice. (`Testing/notes/READ_BUILT.md`)

**Taking a list apart** as Lean writes it (`Testing/notes/LISTS.md`):

```
def sum : List UInt8 → UInt64
  | [] => 0
  | b :: t => b.toUInt64 + sum t

def go (x : List UInt8) (o : List UInt8) : List UInt8 :=
  match x with
  | [] => o
  | b :: t => go t (put o b.toUInt64)
```

In the case `b :: t`, `b` may stand only as `b.toUInt64`, and `t` only as the list in a call of a definition of this kind, this one or an earlier one. From outside, the list in a call is a name: `sum x`, not `sum (f x)`. In front of a `match` the list has its own group: `(x : List UInt8) (o : List UInt8)`, not `(x o : List UInt8)`.
Not there yet: `e :: r` and `++` as a value, `a :: b :: t` and `10 :: t` as patterns, `map`, `filter`, `foldl`. A definition that does something after its own call (`b.toUInt64 + sum t`) needs 64 bytes of work memory for each byte of the list.

## Names nano refuses
* **For a definition:** every name Lean already has (`id`, `max`, `List`, ..; 2,003 names), names like `instAdd`, and `main`: Lean accepts a `main` at the root only with an `IO` type.
  A variable may have these names.
* **Everywhere:** Lean's keywords (167), and ten names Lean refuses only in some places: `rec`, `given`, `requires`, `ensures`, `enumToBitVec`, `enumToBitVec_le`, `eq_iff_enumToBitVec_eq`,
  `_root_`, `_hyg`, `_unsafe_rec` (`Testing/notes/LEX_KEYWORDS.md`).

## Build and check

```
lake build                          # root: Spec, Nano (needs the Sail RV model at ../deps/sail-riscv-lean-435)
(cd Main && lake build Joint JointLean)   # the headline (needs bridge/.lake/packages/con-leche)
lake build JointCloseRV             # root: the RISC-V headline nano_theorem_rv (Sail RV model + con-leche)
Testing/scripts/main_checks.sh      # the merge gate (ROOT=1 for the root steps incl. JointCloseRV, ARM=1 for JointCloseDM, X86=1 for JointCloseX86)
(cd Main && lake -f lakefile-x86.toml --packages=lake-packages-x86.json build JointCloseX86)   # x86-64, needs Kraken next to the repo (deps/kraken)
```

For agents: `Testing/notes/STATUS.md` (current state, gates), `Testing/notes/ROADMAP.md` (owner's rules),
`Testing/notes/TRUST.md`, `Testing/notes/DESIGN.md` (index of design notes; older notes in `Testing/notes/archive/`).
**Removed in consolidation (2026-12-04)** (compiler #1, the Sail ARM model and proofs, `Legacy/`, spikes, generated dumps):
[Testing/notes/ARCHIVE.md](Testing/notes/ARCHIVE.md) lists each with the last commit containing it and a recovery command.
