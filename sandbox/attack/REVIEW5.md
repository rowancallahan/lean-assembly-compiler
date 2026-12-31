# REVIEW5 (sandbox d1e791329, files 19e050d05). CORRECTED: replaces the first version
The first version said of finding 1 "checked, not a bug" and "I constructed the case by hand". Both were wrong: no such check had been made. It also called Kraken "real Kraken 120924f9"; that was not checked (finding 2).

## 1. `kraken_typed_line` and `kraken_blind_line` say nothing when the run starts at the Enter key (key step CHECKED IN LEAN)
- Claimed: SANDBOX.md:180-181, "the same from the Enter key on"; the text in code/Line86.lean says "anywhere in this command", so also `u = s`.
- Really: both end in "up to a state in which the prompt was back" (`Ended`), and allow this state to be `p 0`. `Prompt` (proofs/March.lean:169) means: head of the loop, start of a round, phase 3. The state in which Enter has been pressed IS that (`Entered.waits`: phase s = 3). So with `u = s`, no record done yet, one takes m = 0 and the conclusion holds with nothing said of any later step. It would hold for a sandbox that then writes any block.
- Reproduce: `LEAN_PATH=LEAN lean enter/E.lean`: `prompt_at_enter` (from `Entered` and `Head` at `u = s`, `Prompt` follows) and `until_at_zero` (the shape of `Until`). Three usual axioms. The last step, on Line86.lean itself, is read, not compiled: sand86.sh was not built.
- Not affected, as read: starts later in the command (phase 4 on); `kraken_typed` (phase 17), `kraken_blind` (a program runs), `kraken_never`; `machine_blind_line` (`Kin` looks for the prompt only after a record); `command_writes`, `command_asked`. The property is probably true; the theorem does not state it at its advertised start.
- Repair: let `Ended` count only after the round of Enter is left (e.g. a later round `t` with `Command s t`, `t` not `s`), and add a `fails` theorem for a start at `s`.

## 2. The scripts do not stop at a wrong nano or Kraken commit (REPRODUCED)
- Claimed: the proofs are checked with Kraken 120924f9 and nano cdec48c6 only.
- Really: the guards are `[ "$(git ..)" = COMMIT ] && ...` alone on a line. Under `set -e` a failure left of `&&` does not end the script. code/ring3.sh:6-7, sand86.sh:7-8, change.sh, carry.sh, base.sh, x86.sh:7-8, run.sh:8. sandbox/build.sh:7 is right (`|| { ..; exit 1; }`).
- Reproduced: my Kraken copy has no .git; ring3.sh printed `fatal: not a git repository`, went on and ended with "ok nothing is missing". So another or changed Kraken would be accepted in silence. A dirty tree at the right commit is caught, for that is the last command of the list.
- Consequence for me: my ring3 run passed with a Kraken whose commit is unknown.
- Repair: `|| { echo wrong commit; exit 1; }` on each of these lines.

## 3. A writable partition can hold a boot file (REPRODUCED only with a forced read error)
- `limits_hold` speaks of any number of starts, which takes for granted that our system is what starts. If partition 3 holds a FAT32 volume with EFI/BOOT/BOOTX64.EFI, and partition 1's boot file cannot be read, OVMF starts the one on partition 3, in ring 0 (boot/t.py err). With a healthy disk partition 1 started in the two SATA cases seen; results of the USB cases I did not read.
- I put the file there from outside; that a program with `w:3` can write those blocks follows from its right, and was not tried. No theorem is false; the assumption is missing in the tables.
- Repair: list "the firmware starts sandbox.efi from partition 1, and nothing from a partition that programs may write".

## Looked at, nothing found
- proofs: check.sh, cold: all pass, 29488 constants, 238 modules. ring3.sh: passes (but see 2).
- Any.lean, Ring3.lean, `view`/`back`: read. `Keeps` is false for the page tables' accessed/dirty bits only outside the program's view; documented.
- ring.S, entry.S, boxtables, boxgates: read against what I know of the manuals (flags, NMI, debug, segments, XSAVE, SYSCALL, PCE, TSD); no way out seen. Reading only.
- sys.lean (addresses, wrap-around, rights, typed numbers, limits) and base.lean: read; no wrong bound seen.
- files: spec/Files.lean, Change.lean, statements of `machine_files`, `enter_machine`: read; no empty case seen. FILES.md read in large part.
## Not looked at
- sand86.sh, change.sh, carry.sh, base.sh not built. ASSUMPTIONS.md only its beginning; SANDBOX.md nearly all.
- No attack program was run in ring 3. test.py, obey.py, twin.py, swap.py, demo.py, faults.py, proof_faults.py, byte_faults.sh not run. No `sorry`, axiom or changed byte was planted.
- No damaged FAT32 volume was tried; no test of GPT, two marked disks, or disk errors during a command.
