# Two repairs of Spec, unfinished, kept as patches (2026-12-31)

NOT applied in this tree; no file of Spec/ is changed on this branch. The owner's own yes to pushing a changed Spec/ is still to come. Both are on commit 3033d8a40c75674a90be0b6c57149b179394a73f (keep_round1_lists):

    git checkout 3033d8a40c75674a90be0b6c57149b179394a73f
    git show origin/keep_round1_optionbuild:Testing/notes/SPEC_1_RETURNADDR.patch | git apply --index
    git show origin/keep_round1_optionbuild:Testing/notes/SPEC_2_SERVES.patch | git apply --index

1. The return address: `returnOutside`, `RunsTo`; `Halted` is gone (tree `e093ff281512fa19748356adc216d53ccd6593b1`).
   Built without errors: the RISC-V top theorems, Frees, EntrySrc, ByHand with its RISC-V example; start witnesses on RISC-V and x86-64 with a nop at the return address, and the copy program's whole run on x86-64.
   Not built: ARM, the x86-64 compiler, the joint headline, the rest of the root package; SelfSrc was changed after the last build.
2. `CompileServes` at the end of Spec/Alloc.lean, Testing/membound and the gate step `membound` (tree `b5976714ee09bcc9040b16f7d43042f3399c4f76`).
   Built: Spec, Testing/nano/weird/Broken.lean. The bounds were not yet proved for the compiler with UInt8 when this was saved.

Left: a line of comment at the two Weak statements (why they keep `Runs`), headline pins, all builds and the gate.
A5_RETURNADDR.patch is the earlier form of 1, beside the old statements, on d65598eb9.
