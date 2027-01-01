# cat (XCU cat; XCU 1.4; XBD 12)
Theorem: `cat_correct` (for the files as the launcher has read them). Page read in full; XCU 1.4 only its general rules.

- DONE the files one after the other, byte for byte, any content; nothing else written. `cat_correct`
- DONE no operand: stdin; `-`: stdin at that place, several times allowed (launcher, not proved).
- DONE exit 0; >0 with a message for a file that cannot be read (launcher, not proved).
- DONE option `-u` is taken (launcher; check.py `cat -u a`).
- SYSTEM `-u`: bytes are written as they arrive, without delay.
- DONE XBD 12: `--` ends the options (launcher; check.py `cat -u -- -x`).
- DONE 1.4: after a file that cannot be read the others go on, then >0 (launcher; check.py `cat nofile a`).
- DONE the diagnostic names the operand (launcher; check.py `cat nofile a`).
- DONE unreadable stdin: message, status 2. DONE signals: default.
- PURPOSE input up to 1 MiB, no streaming. C locale only.
