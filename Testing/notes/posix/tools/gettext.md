# gettext, ngettext (XCU gettext; XCU 1.4; XBD 12)
Theorems: `gettext_correct`, `ngettext_correct`. Page read in full; XSH `gettext()`, XBD 8 and `msgfmt` NOT read.

- DONE `gettext [domain] msgid`: the message without catalogue is the msgid; no newline added. `gettext_correct`
- DONE `ngettext [domain] one many n`: `one` if n is 1, else `many`. `ngettext_correct`
- DONE no domain name: a diagnostic is allowed, not required.
- DONE `-d domain`, `--`, `-s` (blank between, newline unless `-n`), `-E`. `gettext_correct`
- DONE `-e`: `\\ \a \b \f \n \r \t \v` and `\N \NN \NNN` (octal); without `-e` nothing is processed. `gettext_correct`
- OPEN the exact words of the escapes have not been read (`\c` is kept as it is; GNU ends the text there). small
- SYSTEM translations from message catalogues (domain, `TEXTDOMAIN`, `TEXTDOMAINDIR`, `LANGUAGE`, `NLSPATH`).
- DONE signals: default.
- PURPOSE C locale only.
