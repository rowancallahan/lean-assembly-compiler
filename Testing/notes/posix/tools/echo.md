# echo (XCU echo; XCU 1.4; XBD 12)
Theorem: `echo_join` (not named `echo_correct`; it speaks of the output, not of a status). Page read in full; XCU 1.4 only its general rules.

- DONE the words with one space between them and a newline; only a newline without words. `echo_join`
- DONE `--` is an ordinary word; no options. `echo_join`
- DONE first word `-n`, or a backslash: implementation's choice (without XSI): printed as it is.
- OPEN XSI: `-n`, `-e`, `-E` are printed (done), and `\a \b \c \f \n \r \t \v \\ \0num` are interpreted. `echo 'a\tb'` prints the backslash. small
- DONE exit 0; >0 if writing fails (launcher). Stdin not used.
- DONE signals: default.
- PURPOSE up to 255 words (launcher; 256 give a message and 2); C locale only.
