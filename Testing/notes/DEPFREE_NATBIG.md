# DEPFREE_NATBIG — a bignum `Nat` library in nano's subset (M4 groundwork, 2026-12-03, FABLE-NAT)

Branch `keep_round1_depfree-nat` (from `keep_round1_depfree`). New files only, all under `bridge/Depfree/`:

| file | lines | content |
|---|---|---|
| `NatBig.lean` | 361 | the nk code (15 defs, one `-- nk:begin … -- nk:end` region), `val`/`Lim`, proofs of add, sub, beq, ble |
| `NatBigMul.lean` | 110 | proof of mul |
| `NatBigDiv.lean` | 134 | proof of divmod |
| `NatBigBits.lean` | 133 | proofs of land / lor / xor |
| `NatBigDiff.lean` | 63 | differential test vs Lean's `Nat` (`#eval`, NOT a proof) + `#print axioms` |
| `NatBigCheck.lean` | 20 | nano front-end acceptance (`emitXs`, same pattern as `SubsetCheck.lean`; NOT a proof) |

No other file is touched. `bridge/lakefile.toml` is NOT edited, so the four proof modules are not yet roots of the
`Depfree` lib: add `"Depfree.NatBig", "Depfree.NatBigMul", "Depfree.NatBigDiv", "Depfree.NatBigBits"` to its `roots`.
They import only `Nano.Main.Prelude` (no con-leche).

## 1. Representation

* Little-endian limbs, one 32-bit limb per `UInt64` word of a `Buf`, so limb products and sums fit in a word.
* `val : Buf → Nat` decodes (`val (x :: xs) = x.toNat + 2^32 * val xs`); `Lim b` = every word `< 2^32`.
* NOT normalized: high zero limbs are allowed. `beq`/`ble` therefore compare values, never buffers. Results are not
  trimmed (add yields `max + 1` limbs, mul `|a| + 1 + 2|b|`).
* Every op returns a flag, 1 = done; anything else is a give-up (`U`). Partial refinement only.
* Loops take fuel. Inside non-recursive wrappers the fuel is the literal `4294967296` (nano's parser accepts a `Nat`
  argument only as a literal, as its own fuel `n` in a self-call, or `len' x` in `m`).

## 2. The code and what is proved

All theorems are in namespace `Depfree.NatBig`. Hypotheses everywhere: `Lim a`, `Lim b`, and the size bounds shown.

| op | nk def | theorem | statement (conclusion) | size bound |
|---|---|---|---|---|
| add | `n51 a b` (loop `n50`) | `add_ok` | flag 1 → `val z = val a + val b ∧ Lim z ∧ |z| ≤ max |a| |b| + 1` | `|a|, |b| < 2^64` |
| sub (truncated) | `n53 a b` (loop `n52`) | `sub_ok` | flag 1 → `val z = val a - val b ∧ Lim z ∧ |z| ≤ max |a| |b|` | same |
| beq | `n55 a b` (loop `n54`) | `beq_ok` | result ≠ 2 → result = `if val a = val b then 1 else 0` | same |
| ble | `n56 a b` (loop `n54`) | `ble_ok` | result ≠ 2 → result = `if val a ≤ val b then 1 else 0` | same |
| mul | `n58 n a b 0` (`n57` = × one limb) | `mul_ok` | flag 1 → `val z = val a * val b ∧ Lim z ∧ |z| ≤ |a| + 1 + 2|b|` | `|a| + 2|b| + 3 < 2^64` |
| divmod | `n59 n a b (n56 b a)` (`n61`, `n62`, `n63`) | `divmod_ok` | flag 1 → `val q = val a / val b ∧ val r = val a % val b ∧ Lim q ∧ Lim r` | `|a| < 2^64`, `|b| + n < 2^64` |
| land / lor / xor | `n66 a b t`, t = 0 / 1 / other (loop `n65`) | `land_ok`, `lor_ok`, `xor_ok` (`bitop_ok`) | flag 1 → `val z = val a &&& val b` (resp. `|||`, `^^^`) `∧ Lim z` | `|a|, |b| < 2^64` |

Loop lemmas (generalized over the accumulator, the index and the carry): `n50_ok`, `n52_ok`, `n54_ok`, `n57_ok`,
`n58_ok`, `n59_ok`, `n65_ok`.

Axioms (`#print axioms`, all nine top theorems): `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no
`native_decide`. Nothing was left unfinished, so there is no pilot file.

How the proofs stay short:
* Every loop runs low limb → high limb, and its lemma is stated on SUFFIXES: "the limbs produced from index `i` on
  decode to the op of `val (a.drop i)` and `val (b.drop i)`". One lemma, `val_drop : val (a.drop k) = L a k + 2^32 *
  val (a.drop (k+1))`, then makes every step linear, and `omega` closes it. No `2^(32k)` appears anywhere.
* Compare (`n54`) also runs low → high, with "the last differing limb wins" (`cmp3`).
* mul: `a * b = a * b₀ + 2^32 * (a * b')`, non-tail recursion on fuel. The shift by one limb is `n50`'s offset
  parameter `d = 1` (read `a` at `i + 1`), not a copy loop.
* divmod: nano has no `/` or `%` (see §4), so there is no limb division. `n59` is the doubling recursion
  `divmod a b = if a < b then (0, a) else let (q, r) := divmod a (2b); if b ≤ r then (2q+1, r-b) else (2q, r)`,
  built from the proved ble / add / sub and `n50` with a carry-in. `b = 0` is a give-up by fuel (Lean's `a / 0 = 0`,
  `a % 0 = a` is NOT answered).
* xor: nano has no `^^^`; on 32-bit limbs it is `(x ||| y) &&& (4294967295 - (x &&& y))` (`xor_enc`).

## 3. The numbers

Differential test `NatBigDiff.lean`, random operands with random high zero limbs, 12 checks per round
(add, sub both ways, mul, land, lor, xor, divmod, beq, ble both ways, beq x x). Columns: agree / differ / give-up.

| run | agree | differ | give-up |
|---|---|---|---|
| 400 rounds, 0–6 limbs, fuel 1000 | 4597 | 0 | 203 |
| 100 rounds, 0–40 limbs, fuel 1000 | 1113 | 0 | 87 |
| 100 rounds, 0–40 limbs, fuel 30 | 1072 | 0 | 128 |

* The give-ups in the first two runs are all divmod: the test only runs it for `a` of ≤ 4 limbs (the `#eval`
  interpreter on `List` buffers is quadratic per add and `2b` grows a limb per level), and `b = 0` gives up.
* Front end: `NatBigCheck.lean` prints `ACCEPTED: [n50, n51, n52, n53, n54, n55, n56, n57, n58, n61, n63, n62, n59,
  n65, n66, m]`.
* Build: the four proof modules build in about 5 s in total.

## 4. Findings about nano's subset (they differ from the task statement)

* The lexer has NO `/`, `%` or `^^^` (`Nano/Lexer/Lex2.lean` header: `+ - * < == &&& ||| <<< >>>` only). Used
  instead: `t &&& 4294967295`, `t >>> 32`, and the xor encoding above.
* `1 - (t >>> 32)` is rejected (`num`), and Lean also mis-elaborates it (`HSub Nat UInt64`). `let u := t >>> 32;`
  then `1 - u` is accepted by both.
* A non-recursive def cannot take a `Nat` parameter, and a fuel def cannot pass its `n` to ANOTHER def (`parse`).
  Hence the literal fuel in wrappers.
* Lean side: with a literal-fuel call as a `match`/`if` discriminant BEFORE the recursive call (first version of
  `n59`), `simp only [n59]` / `unfold n59` did not terminate and `rfl` hit the kernel's recursion limit. Moving those
  calls into non-recursive helpers (`n62`, `n63`) and passing the compare result as an argument (`l`) fixed it. Keep
  this shape for any further non-tail recursion.

## 5. What is NOT done / caveats

* **Ownership is checked by eye only.** `emitXs` covers the Expr side. C's ownership stage (o41, via
  `Testing/depfree/own/b2_nk.sh` on qemu) was NOT run. Reads are hoisted into `let`s before the call that takes a
  pushed buffer. Points to check first: `n51 b b` and `n61`'s `n50 … q q …` pass the same buffer twice as direct
  arguments; `n59` returns its parameter `a` inside a tuple; `n62` reads `r` in `n56 b r` and `n53 r b` and may then
  return it.
* The four modules are not in `bridge/lakefile.toml`, and the `bridge` package itself was not built here (it needs
  con-leche from GitHub). They were built in a scratch Lake project with the same toolchain (v4.35.0-rc3) and the
  25 `NanoExpr` modules.
* shiftL / shiftR, gcd, pow: not written.
* No link yet to con-leche's Nat-op pins (`Kernel/Checker.lean`, `NatOpPins.lean`), and no arena encoding of Nat
  literals in the expr arena.
* Performance: nothing is trimmed, and divmod allocates a fresh buffer per level (depth ≈ bits of `a / b`).

## 6. Next steps

1. Run `b2_nk.sh` on the region and fix what o41 rejects; add the modules to the `Depfree` roots and the region to
   `NK_FILES` / `SubsetCheck.lean`.
2. shiftL / shiftR for a one-limb shift amount: build `2^s` (`s >>> 5` zero limbs, then `1 <<< (s &&& 31)`), then
   `mul_ok` / `divmod_ok` with `Nat.shiftLeft_eq` and `Nat.shiftRight_eq_div_pow`. pow by repeated `n58`; gcd by
   Euclid on `n59`.
3. A trim (drop high zero limbs) so sizes do not grow across chained ops, and `b = 0` answered in a divmod wrapper.
4. State the refinement against con-leche's pins in its own terms (`Nat.div`, `Nat.mod`, `Nat.land`, … on literals),
   in the M3 style (`U` = give-up).
