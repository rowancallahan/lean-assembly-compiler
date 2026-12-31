# What nano must learn to take `lean-aes` as it is
`encrypt` and `decrypt` of https://github.com/keithadler/lean-aes (commit b70ac45, MIT), with all that they call: 40 definitions (a structure, a table and an instance count as one) in `Basic`, `GF`, `SBox` and `Spec`. The two `instance : Zero` were tried only as a form. Not looked at: `Main`, `ofNat`, `toNat`, `toList`, the theorems.
**Compiler:** `keep_round1_lists` at 2ad966564 with the `UInt8` patch (`Testing/nano/lists/uint8/B.patch`), compiled by itself: 865,080 bytes, a fixed point. The trial rules of ARRAYS.md, step 1, are not in it: they are no compiler code yet.
**M** measured here, by `aesgaps.py` and `gaps.py`; the forms alone are in `forms.txt`: 24 taken, all with Lean's values, 50 refused, 0 wrong. **P**: what a plan in `Testing/notes` says.

**In short:** 4 of the 40 definitions go through unchanged: `shiftRows`, `invShiftRows`, `rotWord` and `Nr` (but not its use, `Nr - 1`). Twelve things stop the rest. For four of them I found a step in a plan (8, 9, 10, and a part of 11). For the others I found none; the one that matters most is **the limit of 250 places**.

## The gaps
| | form in lean-aes | what stops (M) | in | planned (P) |
|--:|---|---|--:|---|
| 1 | `structure Window` with 8 `Word`s, `Key` too | **more than 250 places** in one definition. Moving a `Window` by one word: 257. `encrypt key block := cipher (roundKey (keyExpansion key)) block`: 350 with the lists already as `Buf`. `cipher`, five steps that each give a `State`: 265 | 8 | **no step.** PLAN_LIMITS.md, 3, helps lists without a name only, and does not recommend a larger frame; FEATURE_BLOCKERS 26a is open |
| 2 | `State.mapCols (Word.map sbox)`, `mapCols mixColumn` | a function as an argument, also if it is known at each call | 7 | no step for user definitions. LISTS.md 3d is only for `map` and `filter` of lists; FEATURE_BLOCKERS 17 is open |
| 3 | `cipher (roundKey (keyExpansion key)) block` with `rk : Nat → State`, handed on through a recursion | as 2, and the function has caught a list | 6 | as 2 |
| 4 | `instance : XorOp Word := ⟨fun a b => ..⟩`, then `a ^^^ b`; `Zero`, `0 : Word` | the word `instance`; an operator on a structure | 4 | no step; FEATURE_BLOCKERS 10 is open |
| 5 | `b0 : Byte` in a structure | a byte as a field | 6 | refused by the owner's decision (UINT8.md). With `UInt64` fields, 60 conversions stand in the near version |
| 6 | `abbrev Byte := UInt8` | the word `abbrev`; a name for a type at all | 8 | no step |
| 7 | `/-- text -/` in front of a field; `deriving DecidableEq, Repr, Inhabited` | both | 4 | no step |
| 8 | `sboxTable : Array Byte := #[..]` with 256 numbers, `getD b.toNat 0` | `#[..]`, `Array`, `getD`, `b.toNat` | 4 | ARRAYS.md, 3 and 3b |
| 9 | `List Word`: `w :: f n`, `[k.w0, ..] ++ ..`, `w.getD (4 * r + 1) 0` | a list of structures, also a list of `UInt64` | 3 | ARRAYS.md, 3c; `++` step 5 |
| 10 | `i % 8 = 0`, `i / 8`, `4 * r + 1`, `r - 1`, `r + 1`, `Nr - 1`, all in `Nat` | any arithmetic on `Nat`. Taken today: `r = 5`, a number or a `def Nr : Nat := 14` as argument, the `n` of `n + 1` | 10 | `Nat`, step 4 (NAT_STEP3.md) |
| 11 | `def f (rk : ..) : Nat → .. \| 0, .. => ..`; `\| 0 \| 1 \| j + 2`; a recursion on one `Nat` with no other argument | the head; the equations | 3 | the first: ARRAYS.md, step 1. The other two: no step found |
| 12 | `namespace AES`, inside it `namespace Word`, `State`; `s.map f`, `Word.map` | a name of capitals only; a namespace inside another; names with a dot; a call with a dot on a structure | all | no step; FEATURE_BLOCKERS 23 names it, size L |

"in": how many of the 40 definitions have it. `set_option maxHeartbeats 0` and theorems between the definitions are refused, too; taking the definitions out of the files goes round both.

**Taken, and worth knowing:** structures in structures, `s.c0.b1`, `⟨⟨..⟩, ..⟩`, a structure of 16 numbers carried through a loop, `| 0, _, _, acc => acc`, `if a &&& 1 = 0 then ..` on bytes, hex numbers, two `let`s with the same name, comments in front of a `def`.

## The nearest version that nano takes today
`near.lean`, 103 lines, made by `aesgaps.py`: each change is one of the gaps above, and for the first 27 definitions the script shows that nano refuses the text if any one of the changes is taken back (two exceptions: `Byte` beside gap 5, and beside gap 11). The key and the rounds had to be written anew around one `Buf` with the bytes of the round keys (gaps 1, 3, 9, 10): what lean-aes hands on as a function is there read from the `Buf` in each round.
**Tested, not proved:** 41 keys and blocks, encrypted and decrypted, give what lean-aes gives in Lean, with FIPS 197, C.3 among them. 652,758 RISC-V instructions for one block with its key.

**It is not the program for the encrypted disk.** `../seal.lean` is: written anew, 64 bytes at once, without tables, so that the time does not depend on the key. That one is *proved* equal to lean-aes's `encrypt` and `decrypt` in mode XTS, for every key and content, down to the machine code (`../README.md`). A table in memory, as in lean-aes, tells a program that shares the cache something about the key; so for the disk `seal.lean` stays, also when nano takes lean-aes as it is.

## Order, as I would do it
1. **Decide about the 250 places.** Without that, `Window`, `Key` and `encrypt` stay refused, whatever else is built. A structure takes a place for each field wherever it is passed on, also if nobody reads it there. If it could be passed as one place, `Key` would cost 1 instead of 32; what that means for the proofs I have not looked at.
2. Gaps 6 and 7: rewriting in front of the parser. Small, and every Lean file has them.
3. Gaps 2, 3 and 4 by one means: a copy of the definition for each function or instance that is known at the call. `rk` needs the caught list as an extra argument.
4. Gaps 8, 9, 10, 11 as planned.
5. Gap 5: with a byte as a field these 60 conversions go. The decision against it was made before this example.
6. Gap 12 last: taking the names apart by script does the same.

`why` says "`mul` is defined only in line 17: it must be defined before it is used" where the type `Byte` in the head is what is not known. The reason is right for nano, but not of help.

## To run it again
`gaps.py NANORUN COMPILER.bin Nano/Main/Prelude.lean W forms.txt`: each form alone, nano and Lean. `AESLIB=.. aesgaps.py LEAN-AES NANORUN COMPILER.bin Nano/Main/Prelude.lean W WHY.bin`: the definitions; `AESLIB`: a folder with `AES/Spec.olean`. The compiler is made by `build_self_S.py` in the patched tree, then by the old `B2.bin` on its output.
