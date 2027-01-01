<!-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -->
A trial, not a proof of the box. Results: the last section of `../PLAN_PROOF.md`.

    ./setup.sh /tmp/w AArch64_AutoGen_SysRegWrite          # slice of the model
    cp -r Trial /tmp/w/slice/ && cd /tmp/w/slice
    python3 PATH_TO_THIS_FOLDER/giant.py ../Arm/model/Armv9/SysregsAutogen.lean AArch64_AutoGen_SysRegWrite
    LEAN_NUM_THREADS=1 lake build Trial.Split Trial.Acc

`Trial/Keeps.lean`: "writes no register that holds rights". `Trial/Giant.lean`: the same for a run
that starts at EL0, accessor by accessor, and the split of the two generated if-chains. Both assume
nothing with `sorry`; `Giant.lean`'s accessor theorems take a premise on taking a trap that is too
strong (see the plan). For the other roots, `import` in `Keeps.lean` is `Armv9.Instrs64` and the
command is `keeps_closure <function>`.

Run as saved: only `setup.sh` (on a small root). The other steps were run from working copies of the
same files. For the read giant, take `RO_X_read` out of `Giant.lean` (that slice has no `X_read`).
