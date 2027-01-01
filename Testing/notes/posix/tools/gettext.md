# gettext, ngettext (XCU gettext; XCU 1.4; XBD 12)
Theorems: `gettext_correct`, `ngettext_correct`. Page read in full; XSH `gettext()`, XBD 8 and `msgfmt` NOT read.

- DONE `gettext [domain] msgid`: the message without catalogue is the msgid; no newline added. `gettext_correct`
- DONE `ngettext [domain] one many n`: `one` if n is 1, else `many`. `ngettext_correct`
- DONE without `-e -E`, escapes need not be processed. Exit 0, >0 for a wrong number of operands.
- DONE no domain name: a diagnostic is allowed, not required.
- SYSTEM translations from message catalogues (domain, `TEXTDOMAIN`, `TEXTDOMAINDIR`, `LANGUAGE`, `NLSPATH`).
- OPEN `-d domain` (both tools). `gettext -d dom hi` gives 1. small
- OPEN `-e`: C escapes are processed. `gettext -e 'a\tb'` prints the backslash, status 0 (`-e` is taken as a domain). middle
- OPEN `-E` as an option. `gettext -E -d dom hi` gives 1. small, with the lines above
- OPEN `gettext -s msgid...`: one space between, a newline at the end. `gettext -s a` prints no newline, `gettext -s a b` gives 1. small
- OPEN `-n` with `-s`: no newline. `gettext -n -s a` gives 1. small, with the line above
- OPEN XBD 12: `--` ends the options. `gettext -- dom hi` gives 1. small
- OPEN `n` is read as `strtoul` reads it. `ngettext a b ' 1'` prints `b` (also `+1`). small
- OPEN 1.4 STDERR: a diagnostic for a wrong option or number of operands. `gettext -x hi` prints `hi`, status 0; `gettext` is silent. small (needs stderr from the tool)
- DONE signals: default.
- PURPOSE C locale only.
