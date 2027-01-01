# x86-64 back end, proved against Kraken (opt-in; not in the root build)

Design: Testing/notes/X86_PLAN.md (route (a), Spec route S1, division D1). Status: Testing/notes/X86_STATUS.md (M1, M2 `nano_theorem_x86` and M3 native self-host all done). What a reader must trust: Testing/notes/TRUST_READ.md, section "x86-64 (Kraken)". The Spec file is a PROPOSAL, pending owner review.

## Layout

| path | what |
|---|---|
| `Spec/X86/Kraken.lean` | **PROPOSED Spec file** (`Spec.X86.Kraken`), pending owner review: `x86K : Machine` over Kraken, the fixed-length decoder `x86Decode`, `x86Mapping`, `X86Executable` / `X86Writable`. Moving it to `Spec/X86/Kraken.lean` is a pure rename |
| `X86K/` | module names `X86K.*`. Translator in nano source: `JX86`, `JX86Top` (`e124`, `e126`). Machine-independent: `XSem` (`X86Sem`: 20 abstract block facts + `map`, `ram`), `XImg`, `XTarget` (`x86Target : GTarget`), `XStep`, `XLaws`, `XTrans` (`e124_img`), `XTop` (`compileNanoX86`, `C_correct_nanoX86`), `KDivM` (the D1 division loop's arithmetic, no machine). Kraken-bound: `KDec`, `KLoad` (load and store are what they were before 0ed346cb; an access outside the data memory stops), `KBase`, `KBlk1`, `KInst`, `KMem`, `KInstM`, `KBlk`, `KBlkM`, `KDiv` (D1 division block), `KSem` (`x86Sem`), `XRelease` (`C_correct_release_x86K`). M1 (hand-written byte-copy loop): `M1`, `M1Mem`, `M1Prog`, `M1Top`, `Step`, `Read`; `KProbe` |
| `check/` | tests (not trusted): `objdump_check.py` (decoder vs `objdump -d`, with mutants), `image_check.py` (decoder over the translator's and N_x86's whole images), `m1_native.sh`, `DecodeDump.lean`, `M1Bytes.lean` |
| `X86Probe.lean`, `lakefile.toml`, ... | the Phase-1 probe package (standalone) |
| `../nano/v2self/run/shim/shim_x86.c` | native runner (as shim_arm.c) |
| `../nano/v2self/native_x86/` | `test_jx86.sh` (main_checks step `x86`: translator examples, fixpoints, divu/remu differential), `build_jx86.py`, `edge_j/` |
| `../../Main/JointCloseX86.lean` | `nano_theorem_x86` |
| `../../Main/lakefile-x86.toml`, `../../Main/lake-packages-x86.json` | the only build that sees the files above |

Nothing here matches a glob of the root, `Main/lakefile.toml`, `Main/lakefile-arm.toml` or `bridge/` lakefiles. Kraken is
cloned next to the repo, not vendored, never edited:

    cd /home/user/deps && git clone https://github.com/AeneasVerif/kraken && git -C kraken checkout 0ed346cb96b11324208bfecc55392edd8e5a25c7

## Build and check

    cd Main
    lake -f lakefile-x86.toml --packages=lake-packages-x86.json build X86K JointCloseX86   # Spec draft + proofs + the headline
    cd ../Testing/x86/check && ./objdump_check.py 200 && ./m1_native.sh
    # `image_check.py IMAGE.bin` is run on the translator's images by native_x86/test_jx86.sh; the whole gate step: X86=1 Testing/scripts/main_checks.sh

`X86K.M1Top` carries `#guard_msgs` on `#print axioms X86K.copy_correct` = `[propext, Classical.choice, Quot.sound]`.

## M1 (done)

`X86K.copy_correct : CompileCorrectLoaded x86K X86Executable X86Writable compileCopy`: the 68-byte hand-written
program `X86K.m1` (byte copy loop, X86K/M1Prog.lean) is a correct compilation of the identity on bytes, in the
repo's own `CompileCorrectLoaded` statement (Spec/Loader.lean), for every start state `StartCorrect` + `LoaderMaps`
describe, every oracle (every resolution of Kraken's undefined values), every input that fits in the RAM window.
