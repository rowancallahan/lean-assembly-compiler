# F1: the alignment of the return address (a study, nothing in Spec is changed)

`RETURN_ALIGN.patch` applies to `keep_round1_weird2` (tree of d65598eb), and to `keep_round1_lists` and `keep_round1_optionbuild` with `git apply --exclude=Testing/nano/weird/Broken.lean` (checked that it applies, not built there). x86-64: any return address; ARM and RISC-V: 4, as today.

## The lines
    Spec/Top.lean, Machine          + returnAlignment : Nat          (no default: every machine states it)
    Spec/Top.lean, StartCorrect
      old  returnAligned : call.returnAddress.toNat % 4 = 0
      new  returnAligned : call.returnAddress.toNat % machine.returnAlignment = 0
    machines                        x86K 1;  riscv, armDM, armSail 4
`Spec/FROZEN.sha256` is not updated.

## Where `returnAligned` is used
* `Nano/Run/HostOk.lean`, `HostOom.lean` (twice): the premise of the target law `ret_ok`. Generic, so all three machines.
* `Nano/Main/HaltFrame.lean` `halted_of`: the premise of `HaltsAbsent`.
* `ret_ok` needs it on ARM (`ArmTarget`) and RISC-V (`RvTarget`). **x86-64 needs it nowhere**: `retX` and `x86K_halts` ignore it.

## `returnInRam` (4 bytes after the address)
It is used only by `halted_of`, to say that the machine cannot fetch there. Only RISC-V's proof reads it (`riscv_step_none`);
`x86K_halts` and `armDM_halts` ignore it. On x86-64 it is more than needed: a return into the last 3 bytes below ramEnd
(0xC0000000) is not covered. Sound, and of no practical weight; not changed. `returnOutsideCode` (4 bytes apart from the code) is
the same kind of thing: a return 1 to 3 bytes before the code is not covered.

## Checked, with the patch
* Built: `Blocks.ArmDMRelease`, `X86K.XRelease`, `Nano.Main.RvTop` and the Main targets of `Testing/startwitness`.
* `Testing/startwitness/check.sh rv`, `arm`, `x86` pass; new `x86_start_odd`: a correct, loaded start returning to
  0x80004001. Standard three axioms (RISC-V: Sail's besides).
* `Testing/nano/weird/Broken.lean` elaborates.
* NOT run: the gate, `Spec.ARM.Sail`, the `rvend` witness, the membound files (other branch).
* A5 (`A5_RETURNADDR.patch`, keep_round1_optionbuild) adds a second start structure: its `returnAligned` needs the same change.

## RISC-V with 2 (estimate, not done)
The C extension IS on in the configuration Spec uses: `Cfg.misa = 0x800000000014112F` has bit 2 (C), and the Sail model
supports it. So a caller may be at 2 mod 4 and is not covered. `jalr` clears bit 0, so odd addresses cannot occur.
Work: (1) `ret_ok` for a target at 2 mod 4 (`jump_to` then reads `misa` for Zca); (2) a second `fetch_none` in
`Nano/Base/Riscv/Back/Halt.lean` for a PC at 2 mod 4 (the fetch reads a halfword; `pcOK` demands 4 today). Then
`returnAlignment := 2`. Guess: 2 to 4 hours; the risk is in evaluating the Sail fetch.
