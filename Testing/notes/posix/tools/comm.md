# comm (XCU comm; XCU 1.4; XBD 12)
Theorem: `comm_correct`. Page read in full; XCU 1.4 only its general rules.

- DONE three columns: only in file1, only in file2, in both, by byte order (the C collating sequence). `comm_correct`
- DONE `-1 -2 -3`, also grouped; each suppressed column also removes its tab; all three: no output. `comm_correct`
- DONE tabs in front of columns 2 and 3 as the page lists them; newline after each line. `comm_correct`
- DONE unsorted input is unspecified.
- DONE `-` as file1 or file2 is stdin; `--` ends the options.
- DONE exit 0, >0 for an error; a file that cannot be read: message (launcher). `comm_correct`
- OPEN 1.4 STDERR: a diagnostic for a wrong option or number of operands. `comm -x f g` is silent. small (needs stderr from the tool)
- DONE signals: default.
- PURPOSE both files together up to 1 MiB. C locale only.
