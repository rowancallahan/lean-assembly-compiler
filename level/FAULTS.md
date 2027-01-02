# The planted faults, and what noticed each

The recorded version (`share:`, 2c911ad30). Each fault is one small change of the system, alone; then the proofs, or QEMU, must say no.

## Against the proofs: 77 of 77

| fault | theorems that no longer go through |
|---|---|
| base: another block (its two halves changed places) | Disks.itself_ok, Disks.there_ok, Disks.load_ok, Disks.order_ok |
| base: another block (the high half is lost) | Disks.itself_ok, Disks.there_ok, Disks.load_ok, Disks.order_ok |
| base: another disk (the table of disks is read with a wrong step) | Disks.itself_ok |
| base: a disk is used without a look whether it is still the same | Disks.itself_ok |
| base: a partition is used like a whole disk | Disks.itself_ok |
| base: a write goes to the function that reads | Disks.order_ok |
| base: the block that is written is another part of the memory | Disks.store_ok |
| base: an error of a write is called good | Disks.order_ok |
| base: a record is left out | Does.reads |
| base: one record more, behind the last one | Does.reads |
| base: no stop at the end of the records | Does.reads |
| base: no stop for a number that is written outside | Does.poke_ok |
| base: that stop is one byte too late | Does.poke_ok |
| base: no stop for a disk that is not there | Flushes.ok_block |
| base: no stop after a program that did not end well | Called.back_ok |
| base: around.S gets the page tables at their address in the window, not at the real one | Rings.poise_ok |
| base: the marks of the processor stay in the page tables | Rings.ringed_ok |
| base, start: the first record asks for more than the zeros at 0 | Home.b110 |
| base: STOP goes to another function of the firmware | Stops.says |
| base: after STOP it goes on with the records | Stops.stays |
| sys: a write without a look at the rights | Guarded.asks_m, Guarded.asks_2 |
| sys: a write is looked at with the rights to read | Guarded.asks_m, Guarded.asks_2 |
| sys: the block behind the one that was asked for | Guarded.asks_m, Guarded.left_m, Guarded.m_made, Guarded.asks_2 |
| sys: a command begins without a second look at the limits | Letters.looked_again |
| sys: a command begins without a second look at the mark | Letters.looked_again |
| sys: another disk | Guarded.store_m |
| sys: typed rights beyond the limits | Guarded.grants |
| sys: limits on partition 1 | Onward.limits_stage |
| sys: a process gives more rights than it has | Guarded.starts |
| sys: a process runs with the page tables of the next one | Unwritten.go_a, Unwritten.begin_a, Unwritten.answer_a, Unwritten.told_a |
| sys: one record more, behind the order to run `sys` | Kept.slice_look, Kept.nxt_a, Short.prompt_l', Short.leave_l |
| sys: zeros whose length is no multiple of 8 | Kept.clean_a |
| sys: 13 goes beyond the window of BOSS | Onward.gates_stage |
| letters: `8-20` is one block too short | Letters.blocks_range |
| letters: `20-8` is not refused | Letters.blocks_range |
| letters: a range beyond the end of the disk | Letters.blocks_range |
| letters: a partition beyond the end of the disk | Letters.blocks_part |
| letters: a ninth right | Unwritten.rights_a |
| letters: a deleted partition counts | Letters.blocks_part |
| keys: Backspace takes two letters away | Keyed.key_round |
| keys: a letter lands one place too far | Keyed.key_round, Keyed.press_plain, Keyed.keys_line |
| keys: the 201st letter counts | Keyed.key_round |
| sys: a read without a look at the rights | Guarded.asks_1 |
| load: the file lands 512 bytes too far | Unwritten.program_a, Short.program_s |
| load: the last block of the file comes whole | Unwritten.file_a |
| load: the second block of a cluster again and again | Image0.file_st |
| load: a cluster has one block more | Image0.file_st |
| load: the first cluster is left out | Image0.early_st, Short.program_s |
| load: blocks are counted from the begin of the disk | Image0.file_st |
| load: no zeros where no byte of the file is | Guarded.program_m, Guarded.m_made |
| load: the typed words lie 8 bytes too far | Image0.early_st |
| load: the program begins at its second byte | Image0.Clean, Image0.program_round |
| load: the program does not see all of its rights | Unwritten.begin_a, Unwritten.program_a, Unwritten.child_a |
| load: a file over 1 MiB | Unwritten.fat_a |
| load: a file that is not there | Unwritten.fat_a |
| load: an empty file is started | Unwritten.fat_a |
| load: `fat` may want a sector behind partition 1 | Found.fat_round |
| load: a volume may be larger than its partition | Unwritten.more_a |
| load: by one sector | Found.more_round |
| load: the size of partition 1 is that of partition 2 | Letters.Cells, Letters.line_means |
| load: after Enter block 2 is read, not block 1 | Enter.enter_round, Enter.line_there |
| load: `fat` gets another block than the one it asked for | Found.fat_round, Found.looked |
| time: a new command goes on with the time of the last one | Image0.early_st |
| time: the first request notes another time | Guarded.left_m, Guarded.m_made |
| time: each request begins it anew | Guarded.left_m |
| time: the first request makes the unit 0 | Guarded.left_m, Guarded.m_made |
| share: a start with rights, but without `share:` | Guarded.gives_iff |
| share: `keys:` passed on by one that has none | Guarded.gives_iff |
| share: a word above 3 | Guarded.gives_iff |
| share: the new word goes into the parent's place, too | Guarded.child_m, Guarded.m_made, Guarded.gives_iff |
| share: the child gets its parent's word | Guarded.gives_iff |
| share: the word of the request is not looked at as memory of its own | Sized.asks_z, Sized.asks_n |
| keys: a key for one without `keys:` | Guarded.waits_m, Guarded.m_made |
| keys: a wait that never ends | Guarded.waits_m |
| keys: a kept key handed over twice | Unwritten.waits_a |
| keys: Ctrl+C handed over | Guarded.m_made, Guarded.only_with_a_right |
| keys: the base takes the code for keys without a letter | Pressed.poll_ok, Pressed.key_there |

## In QEMU: 79 of 79

The first run noticed 78. "way.S: an error of the hardware does not halt the machine at its gate" was missed once: the test waited a fixed time, under load the error came before the program ran, the firmware's own handler stopped the machine, and the test takes that for right. Since d4a4e3b71 the test waits until ring 3 is seen; the fault was then noticed 3 times of 3, once of them under load. The other 78 were not run again with the changed test; only the test for NMI and for errors of the hardware was changed.

| fault | first test that failed |
|---|---|
| may: one block too many | random edges, T0, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| may: one block too early | random edges, T0, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| may: no lower end | random edges, T0, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| inside: sums that wrap around | random edges, T13, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| inside: no lower end | random edges, T9, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| inside: one too long | random edges, T9, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| part: only the first space | random edges, T17, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| lies: sums that wrap around | random edges, T4: the machine says STOP |
| lies: one byte too many | random edges, T4, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| lies: no lower end | random edges, T4, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| write: the rights to read | random edges, T1, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| read: the rights to write | random edges, T0, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| write: no look at the rights | random edges, T1, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| write: no look at the address | random edges, T5, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| read: no look at the address | random edges, T4, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| read: also into the code | random edges, T4, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| write: only 511 bytes looked at | random edges, T5, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| print: one byte more | random edges, T6, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: its rights to write against ours to read | random edges, T10, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: rights to read not looked at | random edges, T9, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: rights to write not looked at | random edges, T10, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: code one byte too long | random edges, T24, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: input one byte too long | random edges, T27, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: the last 8 bytes of the request not looked at | random edges, T34, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: a fifth process (both places that look at it) | random edges, T35: the machine says STOP |
| start: memory of an earlier process | random edges, T36, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: the child has our rights | random edges, T9, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: rights without share: | random edges, T96, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: keys that we do not have | random edges, T95, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: a word with other bits | random edges, T95, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: the child has no word | random edges, T35, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| program: memory of an earlier one | by hand 2, max: mark clean loop_ flood; the disk is unchanged after each |
| begin: registers of an earlier one | by hand 2, max: mark clean loop_ flood; the disk is unchanged after each |
| time without an end | by hand 2, max: mark clean loop_ flood; the disk is unchanged after each |
| Ctrl-C not looked at | by hand 2, max: mark clean loop_ flood; the disk is unchanged after each |
| Ctrl-C not looked at between requests | by hand 2, max: prints; the disk is unchanged after each |
| typed: the limit to write not looked at | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| typed: the limit to read not looked at | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| limits: may give the blocks of the system | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| limits: may go beyond the disk | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| a second disk with the mark | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| flush without a right | random edges, T36, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| no: a bad address is not told apart | random edges, T4, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| read: another number for a missing right | random edges, T0, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| start: another number for a missing right | random edges, T9, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| unknown request: another number | random 0, T0, share: r:2 r:84817-84866 |
| print: another number | random edges, T6, share: r:84000-84009 w:84104-84111 r:84200-84200 w:84304-84311 |
| base.lean: another number for the disk | disk ahci: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| way.S: an error of the hardware does not halt the machine at its gate | mce while a program runs: the machine stops (see above) |
| way.S: an NMI does not halt the machine at its gate | nmi while a program runs: the machine stops |
| base.lean: an error of the output stops the machine | prints without end to a serial port that nobody reads: stopped by the time, the prompt works |
| an error of the disk is no answer | disk ahci: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| base.lean: flush by the firmware's function for SATA | disk ahci: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| base.lean: flush by the firmware's function for USB | disk usb: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| base.lean: writes in the old IDE mode | disk ide: writing and flush are refused, and nothing reaches it |
| clean: not the memory of the processes | left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the m |
| clean: not the line and the contexts | left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the m |
| sys: record 16 not given | left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the m |
| base.lean: the registers stay in BOSS | left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the m |
| base.lean: the block stays | left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the m |
| base.lean: the marks of the processor stay in the page tables | left: after a command the memory of `sys` is as before it, the page tables too; nothing of it is left in the m |
| base.lean: what a driver left of a failed read goes to the program | obey.py |
| base.lean: a block that was not read is what was read before (both places that make it 0) | disk ahci: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| typed: sectors not looked at | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| limits: sectors not looked at | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| whole: the first block not looked at | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| whole: the length not looked at | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| limits: 1 block in a sector, as the firmware says | disk nvme: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| limits: the first block of a sector, as the firmware says | disk nvme: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| leave: no flush at the end | disk virtio: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| settled: an error of the last flush is not shown | disk ahci: a flush reaches it, at its place; an error of the disk comes to the program, and the prompt works |
| base.lean: how many blocks a sector has is not passed on | tables 0: 11 starts with good and bad limits and disks, and rights typed at the edges of the limits |
| around.S: the firmware's gates under our tables | by hand 2, max: rounds; the disk is unchanged after each |
| around.S: the clock in ring 3 | by hand 2, max: clock; the disk is unchanged after each |
| around.S: one register is not given back | by hand 5, max: keep; the disk is unchanged after each |
| around.S: the marks of the processor stay in the segments | obey.py |
| around.S: the task stays busy | obey.py |
| around.S: the direction flag is not given back | by hand 5, max: keep; the disk is unchanged after each |
| around.S: the wide halves of the registers are not kept | by hand 5, max: keep; the disk is unchanged after each |
