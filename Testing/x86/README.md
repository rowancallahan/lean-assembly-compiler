# x86-64 back end, proved against Kraken (opt-in; not in the root build)

Design: Testing/notes/X86_PLAN.md (route (a), Spec route S1, division D1). Status: Testing/notes/X86_STATUS.md.

## Layout

| path | what |
|---|---|
| `Spec/X86/Kraken.lean` | **PROPOSED Spec file** (`Spec.X86.Kraken`), pending owner review: `x86K : Machine` over Kraken, the fixed-length decoder `x86Decode`, `x86Mapping`, `X86Executable` / `X86Writable`. Moving it to `Spec/X86/Kraken.lean` is a pure rename |
| `X86K/` | Kraken-bound proofs (module names `X86K.*`): step lemmas, M1 |
| `check/` | tests (not trusted): objdump differential test of the decoder, native run of M1 |
| `X86Probe.lean`, `lakefile.toml`, ... | the Phase-1 probe package (standalone) |
| `../nano/v2self/run/shim/shim_x86.c` | native runner (as shim_arm.c) |
| `../../Main/lakefile-x86.toml`, `../../Main/lake-packages-x86.json` | the only build that sees the files above |

Nothing here matches a glob of the root, `Main/lakefile.toml`, `Main/lakefile-arm.toml` or `bridge/` lakefiles. Kraken is
cloned next to the repo, not vendored, never edited:

    cd /home/user/deps && git clone https://github.com/AeneasVerif/kraken && git -C kraken checkout 120924f904a2c541a446c2cd898a24b44c0181a7

## Build and check

    cd Main
    lake -f lakefile-x86.toml --packages=lake-packages-x86.json build X86K      # Spec draft + proofs
    cd ../Testing/x86/check && ./objdump_check.py 200 && ./m1_native.sh

`X86K.M1Top` carries `#guard_msgs` on `#print axioms X86K.copy_correct` = `[propext, Classical.choice, Quot.sound]`.

## M1 (done)

`X86K.copy_correct : CompileCorrectLoaded x86K X86Executable X86Writable compileCopy`: the 68-byte hand-written
program `X86K.m1` (byte copy loop, X86K/M1Prog.lean) is a correct compilation of the identity on bytes, in the
repo's own `CompileCorrectLoaded` statement (Spec/Loader.lean), for every start state `StartCorrect` + `LoaderMaps`
describe, every oracle (every resolution of Kraken's undefined values), every input up to 2^20 bytes.
