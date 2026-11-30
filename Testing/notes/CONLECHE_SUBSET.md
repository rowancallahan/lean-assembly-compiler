# CONLECHE_SUBSET: what it would take for nano to compile con-leche (research note, no code changed)

Method and limits. con-leche pinned 3b37939f (the one `bridge/`/`Main/` require). Counts below come from a regex pass over the
import closure of `Main.lean` (89 files), not from the Lean elaborator, so they are approximate (±10%). I did NOT run nano's front
end on con-leche files: nano accepts only a closed text of first-order defs ending in `m`, so any single con-leche def is rejected
at the first unknown type/name and the reason would be uniformly "none" (ParSpec returns `none`, `emitXs` throws "names"); the
classification below is therefore by feature, from the grammar. CORRECTION: `Testing/notes/CLOSE_A.md` EXISTS on branch `origin/keep_round1_close-a` (187 lines; I wrongly said it was missing because my branch search had not returned yet). It already covers this question with measured numbers (option A: extend nano until con-leche compiles as is, > 150 days; option B: rewrite a checker `nk` in the subset with a refinement proof; a first slice `Testing/close_a/ndr.lean` reads tinyg.ndjson under nano byte-identically to con-leche's parse). Treat CLOSE_A.md as authoritative where it differs from the regex-based counts here; the nano-friendly-fork recommendation below is the same as its option B.

## 1. Inventory: what `con-leche --verified FILE.ndjson` executes
Import closure of `Main.lean` = 89 files, 49,716 lines, but ~16% of that is proofs about the checker (`Verify/`, 7,844 lines, plus
~1,270 theorems elsewhere). Executable part (defs/abbrevs/instances in closure minus `Verify/`): **1,555 declarations, ~17,600 lines**.

| layer | files | lines (incl. proofs) | what it does |
|---|---|---|---|
| `Main.lean` | 1 | 485 | CLI, exit codes, `--jobs`, stats |
| `ConLeche/Driver/` | 5 | 2,566 | parallel parse (`OwnerParse`), check pool (`CheckPool`), parallel install (`ParInstall`), phases (`Run`), stats. IO, `Task`s, mutexes. 10 `partial def`s |
| `ConLeche/Frontend/` | 16 | 14,230 | ndjson scan + parse to `Declaration` (`Scan/`, `ExportC` 683, `Stream` 325), prelude index (`Prelude`, `Prepare`), `Rounds*` (1,054), `NatOpGround`. Heavy on `ByteArray`/`UInt8`/`USize`/`UInt32` (447 USize, 335 ByteArray uses) |
| `ConLeche/Cached/` | 8 | 5,294 | the fast checker the binary runs: `CheckerC`, `CoreC`, `ExprOpsC`, `StateC`, `ParsedC`, `Installed`, `InstallSkel` (`Cached.checkDecls`) |
| `ConLeche/Kernel/` (+`Inductives/` 5.8k) | 49 | 19,297 | the Lean-kernel re-implementation: `Expr` (1,050), `ExprOps` (3,021: instantiate/abstract/lift/whnf helpers), `Core` (2,115), `Level` (410), `Env` (696), `Checker*`, `DeclCheck`, `CheckDecl`, inductive/recursor/quot installers |
| `ConLeche/Verify/` | 10 | 7,844 | theorems only (not executed) |

Data types: ~100 `structure`s, ~60 `inductive`s in the closure; the core ones are `Expr`, `Level`, `Name`, `Literal`, `ConstantInfo`,
`Declaration`, `Env`, `FEnv`, `CheckError`, `CheckMode`, plus per-phase records (`CState`, `PendingCheck`, `InstalledEnv`, ...).
Pure path vs driver: `Cached.checkDecls .verified pins ds` (what the theorem names) is pure; the binary adds only parse, parallelism and IO.
A nano port needs only the pure path (bytes in, one verdict out), single-threaded.

## 2. nano's accepted subset (ParSpec / DsSpec / ExprSpec; EXPR.md §1)
Only: types `UInt64`, `Nat` (fuel counter / literals only), `Bool`, `UInt8`, `Buf`, `List UInt8` (first param = the input), `A × B`;
first-order top-level defs `def f (a : T) : R := e`; fuel loops `def f : Nat → S.. → R | 0, .. | n+1, ..` with tail self-calls only;
expressions: `+ - * &&& ||| ^^^ <<< >>>`, `if a ==/< b`, `let x := v`, `let (a,b) := v`, tuples, application, the 9 prims
(`rd len len' put bnew bsize bget bset bpush`), literal `match` (desugared by `DsSpec` to `if`), `[]`. Rejected tokens: `Int64`, `≤ ≠ && ||`.
Limits: def slot count / result width < 2^20, input ≤ 2^20 bytes, buffers 2^21 words (`NoCap`). No heap objects other than the flat buffers.

## 3. Gaps by feature (counts: executable decls in the closure that mention the feature; one decl can count in several rows)
| feature (nano lacks it) | decls | where | examples |
|---|---|---|---|
| user inductive/structure types (Expr, Name, Level, Declaration, Env, ...) | 1,061 (68%) | everywhere | `Expr`, `Level`, `ConstantInfo`, `CState` |
| `match` on constructors / non-literal patterns | 583 (37%) | Kernel, Frontend | `Expr.app f a`, `Level.max`, `.ok/.error` |
| `Option` | 482 (31%) | all | `find?`, `get?` results |
| `Except`/`throw`/`pure`/`.ok .error` (error monad) | 406 (26%) | Frontend, Cached | `checkDecls : Except CheckError Env` |
| List ops (`::`, `++`, `head?`, `length`, reverse) beyond bytes | 344 (22%) | Kernel, Frontend | args lists, level lists (nano has only `List UInt8`) |
| implicit/dependent binders, universe params, proofs in signatures | 344 (22%) | Cached, Kernel | `{α}`, `(h : ..)`, `∀` in types |
| higher-order (`fun`, `map`, `foldl`, `filter`, `any`, `all`) | 338 (22%) | all | traversals, `List.all` over decls |
| `do`-notation, `let mut`, `for`, `while`, `←` | 323 (21%) | Cached 753 lines, Driver 272 | `do` blocks in the checker monad |
| Nat arithmetic/compare beyond fuel (`≤ ≠ && ||`, big Nat) | 314 (20%) | Frontend 211, Kernel | literal values, indices, hashes |
| `ByteArray` | 131 (8%) | Frontend, Driver | ndjson buffers (nano: `Buf`/`List UInt8`, close) |
| `Array` | 120 (8%) | Driver, Frontend, Cached | decl arrays, work queues |
| `USize`/`UInt32`/`UInt16` | 118 (8%) | Frontend (447 USize, 72 UInt32) | scanner positions (nano: `UInt64` only) |
| string interpolation / `toString`/`repr` | 99 (6%) | error messages, stats | |
| well-founded recursion (`termination_by`/`decreasing_by`) | 75 (5%) | Frontend 58 | scanner loops (nano: only `Nat` fuel loops) |
| IO / Task / Ref / Mutex | 73 (5%) | Driver (229 IO uses) | parallel driver (not needed in the pure port) |
| `String`/`Char`/`Substring` | 65 (4%) | Kernel names, Main | `Name` components |
| `HashMap`/`HashSet`/`TreeMap` | 64 (4%) | Kernel 168 uses, Cached 29 | env tables, memo caches (hot path) |
| typeclasses/instances/`deriving` (`BEq`, `Hashable`) | 45 (3%) | Kernel | `deriving BEq, Hashable` on Expr |
| `partial`, `unsafe`, `@[extern]`, `implemented_by`, `@[inline]` | 24 (2%) + 197 attr uses | Driver, Frontend | |
| mutual recursion | 3 | Kernel, Cached | |
Decls that use none of the listed features: **70 of 1,555 (4.5%)**; these are tiny helpers. Only 189 decls are blocked ONLY by "user types",
so even with structures supported most decls are blocked by several features at once (Option+match+Except+higher-order).

Two gaps are not about syntax at all:
* **No heap / no sharing.** nano has no heap objects: all data lives in flat buffers addressed by `UInt64`. con-leche's kernel is built on
  hash-consed trees (`Expr` with cached hashes/loose-bvar ranges, `HashMap`-keyed whnf/infer/defeq caches). A port must encode
  `Expr`/`Level`/`Name` as struct-of-arrays indices (node id → kind, a, b, hash), which rewrites every function that touches them.
* **Size/memory caps.** Input ≤ 2^20 bytes and buffers ≤ 2^21 words. The prelude `tinyg.ndjson` is 8,010,683 bytes, i.e. 8x over the input cap;
  the reference binary needs 0.09-1.6 GiB RSS (0.09 GiB for the 2.4k-decl prelude alone). Doing the one prelude check in nano needs the
  cap raised or input streaming (nano's `m` takes one `List UInt8`).

## 4. Effort per category (S ≈ days, M ≈ weeks, L ≈ months; "FE" = front end/emitter only, "P" = needs new proofs)
| item | size | FE / P | note |
|---|---|---|---|
| `Bool`, `≤ ≠ && \|\|`, `Option` as tagged `UInt64` pairs, literal-only `match` | S | FE + small P | desugaring in DsSpec style (`≤` as `<` or `==`; extends the existing proved desugarer) |
| `UInt32`/`USize`/`UInt8` as masked `UInt64` | S-M | FE + P (`Ev` semantics of masks) | scanner uses them heavily |
| Nat as bignum / `Nat` ops beyond fuel | M | P | EXPR.md "Nat step" already types literals as Nat; con-leche mostly uses Nat < 2^64 in practice (ids, indices) -> UInt64 may suffice, but needs an assert/capacity story |
| structures (named fields) | M | FE + P | = flat tuples with names; `Prod.casesOn` machinery exists; widths < 2^20 cap |
| non-recursive inductives / constructor `match` | M-L | FE + P | tagged sums over flat words; new `Ev` rules and emitter shapes; ExprSpec fragment `X` gets new constants |
| recursive inductives (Expr/Level/Name trees) + HashMap | **L** | FE + P (core) | the heap problem above: needs an arena/DAG-in-buffers library with a proved spec; every Kernel function changes |
| general recursion (structural + WF, mutual) | M-L | FE + P | now only fuel loops with tail calls; non-tail recursion needs a stack model and proofs (the compiler theorem is about tail `CONTINUE`) |
| higher-order / closures / typeclasses | L (or avoid) | FE + P | cheaper to defunctionalise by hand in the fork |
| `do`-notation/Except/IO | M (desugar) | FE | monadic code in the pure path is mostly `Except`; desugars to `match`; drop IO/Task by using the sequential pure checker |
| `Array`/`ByteArray`/`String` | M | FE + P | `Buf`/`List UInt8` cover bytes; arrays of words = `Buf`; strings as bytes |
| caps (input 2^20, buffers 2^21 words) | S-M | P (statement + `NoCap`) | choose streaming or raise the caps |

## 5. Suggested order and the "nano-friendly fork" option
Extending nano to the full surface above is mostly L-sized work with new proofs at every step. The cheaper route is a **nano-friendly fork of
the pure checker written in nano's subset** (a few thousand lines, not 17k): same algorithm as `Cached.checkDecls` (so the existing
con-leche proofs/differential tests stay the oracle), but with
(1) data as struct-of-arrays in `Buf`s (Expr/Level/Name as node ids), hash tables as open-addressed `Buf`s (hash = `UInt64` arithmetic),
(2) loops as fuel loops with explicit worklists instead of recursion (the style of nano's own `E` emitter: "worklist machine: no recursion in the subset", EXPR.md §4),
(3) a verdict byte as the output, input streamed in chunks or caps raised.
Then run the fork under nano and diff its verdicts against the reference binary on the existing exports (TinyG prelude, Joint closure, the
200-theorem spot-check with 5 wrong ones) as a differential test before any proof effort.
Order: (a) small FE features (Option/`≤`/`≠`/masks) and cap decisions, since they are cheap and unblock the fork's scanner; (b) the buffer
arena/hash-table library with a spec; (c) port Level + Expr ops (instantiate/abstract/whnf/defeq) as worklist loops, test against `Kernel/`;
(d) inductive/recursor installers (5.8k lines in the reference; likely the largest part of the port); (e) Frontend scanner (ndjson, 14k lines but
only ~2.6k in the core scan/parse path); (f) only then consider proving the fork equivalent to `Cached.checkDecls` (the hard part), or
accept it as a second independent checker whose verdict is trusted by nano's compiler proof rather than by a soundness theorem.
Rough total for the fork: M-L for a working differential-tested port (several person-months), L for a proof of equivalence; extending nano to compile
the unmodified 17.6k executable lines: L+ (beyond the fork, because of heap/recursion/typeclass support), not recommended first.
