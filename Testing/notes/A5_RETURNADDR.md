# A5: a real return address (a proposal, kept as a patch)

`A5_RETURNADDR.patch` is on commit d65598eb9d2365f7932de4b22768f8f221c8c8d6 and is NOT applied in this tree.  To use it:

    git checkout d65598eb9d2365f7932de4b22768f8f221c8c8d6 && git show origin/keep_round1_optionbuild:Testing/notes/A5_RETURNADDR.patch | git apply --index

The result is git tree `fa26cbb1c16993bd99cfe875a649dc5e0a5840ce`.  Nothing in Spec/, Main/Joint.lean, Main/CleanStop.lean or the compiler changes.

What it says: memory may exist at the return address (`returnOutside` for `returnAbsent`), and the run arrives there for the first time (`RunsTo` for `Runs`, the program counter and `Halted`).
Proved on RISC-V, ARM and x86-64, with the headline, the clean stops and every outcome (Main/ReturnTo*.lean); start states with an instruction there exist (Testing/startwitness/Return*.lean).

Gate steps passed on that tree: spec, generated, joint, rv, x86, arm, root, startwitness.  Not run: the program tests, rv_leanchecker, leanchecker on the new files.
Whether Spec/ takes the new lines is the owner's decision.
