# What `NanoDoes` asks that nano's theorem does not give yet

`NanoDoes` is in `Restricted/Kernel.lean`; nano's statement is `CompileCorrect` (`Spec/Alloc.lean`)
with `Cfg` (`Spec/Riscv.lean`).

1. **`try_step`'s two arguments.** nano's `Runs` takes `try_step 0 false` only. `NanoDoes` asks that
   at every state before the return there is a next state, the same for all arguments.
2. **pc inside the code** at every step before the return. nano's theorem speaks of the end only.
3. **Memory region.** `Cfg` has one region from 0x80000000. Here it begins at 0 (box.S writes the timer).
4. **`returnAbsent`.** nano asks that no byte is loaded at the return address. Here our code is there.
5. **Other CSRs.** `NanoDoes` asks that every register that is not an x register is as before (but pc,
   nextPC, the instruction count). nano states `Cfg` again and the saved x registers only.
6. **No register or byte goes away.** nano says memory outside output and work is unchanged; it does
   not say that the bytes inside them are still present.
7. **This program.** A certificate for the compiled `Box/Program.lean`, a proof that it computes `m`,
   and that its memory need fits in the 16 MiB work block.
8. **Privilege.** `NanoDoes` says the code stays in Machine mode while it runs (needed since time can
   pass in User mode). True: it has no `mret`. `nano`'s theorem does not say it.

`Cfg` asks PMP entries all zero, `mstatus` = 0xA00000000, `mcountinhibit` = 0: the kernel gives these.
