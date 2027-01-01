# cat (XCU cat; XCU 1.4; XBD 12)
Theorem: `cat_correct` (for the files as the launcher has read them). Page read in full; XCU 1.4 only its general rules.

- DONE the files one after the other, byte for byte, any content; nothing else written. `cat_correct`
- DONE no operand: stdin; `-`: stdin at that place, several times allowed (launcher, not proved).
- DONE exit 0; >0 with a message for a file that cannot be read (launcher, not proved).
- OPEN (launcher, SONNET-POSIX) option `-u` (also with XBD 12: options are options). `cat -u f` gives 2. small
- SYSTEM `-u`: bytes are written as they arrive, without delay.
- OPEN (launcher, SONNET-POSIX) XBD 12: `--` ends the options. `cat -- f` gives 2. small, with the line above
- OPEN (launcher, SONNET-POSIX) 1.4: after a file that cannot be read go on with the others, then >0. `cat nofile f` writes nothing. small
- OPEN (launcher, SONNET-POSIX) the diagnostic should tell which operand failed (1.4 asks only for a diagnostic; ours names none). `cat f nofile`. small
- DONE unreadable stdin: message, status 2. DONE signals: default.
- PURPOSE input up to 1 MiB, no streaming. C locale only.
