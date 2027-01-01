# gettext, ngettext (XCU gettext; XCU 1.4; XBD 12)
Theorems: `gettext_correct`, `ngettext_correct`. Page read in full; XSH `gettext()`, XBD 8 and `msgfmt` NOT read.

- DONE `gettext [domain] msgid`: the message without catalogue is the msgid; no newline added. `gettext_correct`
- DONE `ngettext [domain] one many n`: `one` if n is 1, else `many`. `ngettext_correct`
- DONE no domain name: a diagnostic is allowed, not required.
- DONE `-d domain`, `--`, `-s` (blank between, newline unless `-n`), `-E`. `gettext_correct`
- DONE `-e`: the escapes of ISO C string literals (`\\ \' \" \? \a \b \f \n \r \t \v`, octal, `\x` hex); without `-e` nothing is processed (unspecified without `-s`, the default `-E` with it). The optional `\c` is not taken. `gettext_correct`
- SYSTEM translations from message catalogues (domain, `TEXTDOMAIN`, `TEXTDOMAINDIR`, `LANGUAGE`, `NLSPATH`).
- DONE signals: default.
- PURPOSE C locale only.
