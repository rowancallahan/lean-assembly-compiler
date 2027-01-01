# RFL_CHECK: a second check that nano reads a program as Lean does

Branch `keep_round1_rflcheck`, files in `Testing/rflcheck/`. Nothing in nano, Spec/, Main/ or Testing/trialexport changed.

## What is proved (once, `Sound.lean`, Lean's 3 axioms)

`Typed.lean`: a typed expression `Tm` (contexts are lists of types) with two readings: `den`, its value in Lean's types, and
`x`, the untyped term that nano's table holds. `x` includes nano's rewriting of conditions (`∧ ∨ && || ! ≤ ≠`) and of `UInt8`.

`Rfl.correct`: if every def's `den`, with its calls read as given functions, is that function (`Program.Holds`), and
`emitXs src` is the table of the typed program, then `Trial.CodeComputes src m`: the statement of the tool's `nano.correct`.
`m` is compared only on inputs below 2^64 bytes. Loops: the induction is done once (`loop_ok`); a program shows only the
clauses `0` and `n+1`, the latter with the recursive call read as the Lean def.

## Per program (`rflcheck.py OUT FILE..`, untrusted)

`Gen.lean` guesses the typed form from nano's table and the Lean defs' types and writes `OUT/Check.lean`. A wrong guess can
only make a proof fail. What a person reads there, per def, is the statement:

```lean
theorem same_1 (a0 : UInt64) (a1 : UInt64) : d_1.den F_1 (a0, a1, PUnit.unit) = User.smax a0 a1 := by
  exact rfl
```

Two levels of proof: `rfl`; `unfold` (first compute nano's side by rewriting and open the Lean def with `eq_def`).
A third (`split` every test) exists in the script and proved nothing that the second did not.
The kernel proves `emitXs src = .ok table` (`full`, no hypothesis); with `--computed` it is only run by `#eval`.

## Measured: 74 programs (28 kernels, 46 CLI tools)

| result | programs |
|---|--:|
| all defs by `rfl` | 36 |
| some def needed `unfold` | 18 |
| not checked | 20 |

The 54 that pass were all run again with the text step in the kernel: all pass (36 `rfl`, 18 rewriting). Seconds to check
a program: median about 30, slowest 213. 12 CLI tools (texts of 4.8 to 7.4 KB) run out of memory at a 6 GB limit and pass with
13 GB (`fold` peaks at 6.4 GB). The 20 that do not pass were last run without the kernel text step. `run.sh OUT` repeats it.

| not checked | programs | cause |
|---|---|---|
| `usqrt` (math library) | editdist, gcdlcm, hamming, isprime (also `base`), isqrt_dec (also `m`) | kernel out of memory; why was not found |
| only `m` fails | dd, grep, od, sort, histogram, sieve | not examined |
| one other def | kadane (`kd`, recursion depth), printf (`signed`) | not examined |
| Lean out of memory or over 5 minutes | cal, more, sed, uuencode, wc, collatz | the kernel or elaborator unfolds a loop instead of comparing |
| no file written | tr | a field named `to` is a keyword once `Gen` is imported |

So "plain rfl, easy to read" holds for about half the programs. The weak point is Lean's definitional equality itself:
which side it unfolds first is a heuristic, and a wrong choice runs a loop or counts a big constant one by one. Lean alone
cannot prove `f (n+1) h = f n (h * 0x100000001b3)` by `rfl` (kernel memory); with `rw [f.eq_def]` it can.

## Planted wrong readings (`planted.py`)

nano reads one text, Lean's side has one change: operator precedence, swapped operands, swapped arguments, `<` to `≤ b-1`,
where a byte wraps, loop step off by one, zero clause, loop count. All 8 refused; the unchanged one passes.

## Not covered

* `match` on a byte list (`::`): nano makes a loop with another signature; no link to Lean's recursion is written. None of
  the 74 programs uses it.
* Enums, `Option`, sum types, `let` of a comparison's value as a `Bool`, `Int`, `Nat` arithmetic: not in `Tm`.
* Structures: as pairs. The statement then says `pairs_T (f ..)`.
* `Testing/trialexport` stays the main path; this one is for reading.

## One complete program (`cli/tools/upper.lean`)

The program (nano's text and Lean's source are the same lines):

```lean
def up (c : UInt64) : UInt64 := if 97 <= c && c <= 122 then c - 32 else c
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, o => o
  | n + 1, x, i, o => go n x (i + 1) (put o (up (rd x i)))
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
```

The typed expression, from nano's table (`.var` counts binders from the innermost, as the table does):

```lean
def d_0 : Def [] ⟨"up", [.u64], .u64⟩ :=
  .plain (.ite (.tru (.and (.dec (.cmp .le .u64 (.lit 97) (.var .z))) (.dec (.cmp .le .u64 (.var .z) (.lit 122)))))
    (.bin .sub (.var .z) (.lit 32)) (.var .z))
def z_1 := .var .z                                   -- go, clause 0
def s_1 :=                                           -- go, clause n+1
  .self (.cons (.var (.s (.s (.s .z)))) (.cons (.bin .add (.var (.s (.s .z))) (.lit 1))
    (.cons (.prim .put (.cons (.var (.s .z)) (.cons (.call .z (.cons (.prim .rd
      (.cons (.var (.s (.s (.s .z)))) (.cons (.var (.s (.s .z))) .nil))) .nil)) .nil))) .nil)))
def d_1 := .loop z_1 s_1
def d_2 : Def _ ⟨"m", [.bytes], .bytes⟩ :=
  .plain (.call .z (.cons (.prim .len' (.cons (.var .z) .nil)) (.cons (.var .z) (.cons (.lit 0) (.cons .nil .nil)))))
```

Its meaning is Lean's definitions (types shortened):

```lean
theorem same_0 (a0) : d_0.den F_0 (a0, ()) = up a0 := by rfl
theorem zero_1 (b0 b1 b2) : z_1.den F_1 () (b2, b1, b0, 0, ()) = go 0 b0 b1 b2 := by rfl
theorem step_1 (n b0 b1 b2) :
    s_1.den F_1 (fun e => go n e.1 e.2.1 e.2.2.1) (n, b2, b1, b0, n + 1, ()) = go (n + 1) b0 b1 b2 := by rfl
theorem same_2 (a0) (_ : a0.length < 2 ^ 64) : d_2.den F_2 (a0, ()) = m a0 := by rfl
```

So, by `Rfl.correct` and the kernel's proof of "nano reads the text as this table" (`--text-in-kernel`):
`theorem full : Trial.CodeComputes src m`.

## Box/Program.lean (branch keep_round1_restricted, a52dca7)

PROVED, by `Testing/trialexport`, not by this check: `oracle.py --text-in-kernel` and `prove.sh check` give `nano.reads`,
`nano.computes`, `nano.correct` for the file's own bytes (2208 bytes, 8 defs, text step 23.5 s), Lean's 3 axioms. Plain `rfl`
fails on it (Lean runs out of memory). `m` is the re-elaborated copy; equality with the Box package's own `m` was not tried.

## One command (`check.sh FILE [OUT]`)

Proof tried in this order, and the label says which: plain `rfl` (PROVED BY RFL); `rfl` after rewriting, then
`trialexport`'s proof (PROVED AFTER REWRITING). Writes `OUT/page.txt`; on success a line in `CHECKED.md`; `checked.py`
(gate, no Lean) rewrites a line to ONLY TESTED when a hash no longer fits. Anything missing: NOT CHECKED, status 1.
Only RISC-V so far. Needs the Sail model.

## The last theorem (`Last.lean`), and what a reader of it trusts

`AnswerOrError`: if `mC src = code` and the start is correct, every run of `code` ends with too little memory (status -12), the
answer `m input` (status 0, also if empty), or the answer too long for the output block (status -34); nothing else in memory
changed. nano's size limit (-105) does not occur. It does not say which runs get the answer: the page adds one test run.

`trust_closure` on the statement: 59 constants, 130 lines (Spec/Top, Alloc, Machines 90; `StopsWith`, `EndsWith`, `roomStatus`
in Nano/Main/CleanStop 27; the statement 13). No reading rule. Not counted: the machine model, `m` with the prelude, and `mC`
(1,289 constants, about 6,900 lines) which stands only in `mC src = code`; that a file's bytes are `mC` of the text is not
proved here.

`trialexport`'s `m_on_<T>` as written does depend on the reading rules (`NoCap`, `compileC`: about 5,800 lines of Nano/Lexer
and Nano/Parser), so "Spec/ only" is wrong for it.

Status: run on RISC-V with the Sail model for `true.lean` and `upper.lean` (pages in `Testing/rflcheck/pages/`, lines in
`CHECKED.md`; about 15 s per program once the model is built, which takes 17 min). Closure of the finished theorem, `mC` not
opened: 5,251 constants, 64,751 lines, of which the Sail model 64,547. Axioms: Lean's 3 and 74 functions the Sail model leaves
undefined. ARM and x86-64 are not written into `check.sh`; its `trialexport` fallback has not yet succeeded on any program.
