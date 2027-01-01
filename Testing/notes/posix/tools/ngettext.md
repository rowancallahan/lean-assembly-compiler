# ngettext (XCU gettext and ngettext; XCU 1.4; XBD 12)
Theorem: `ngettext_correct`. Page read in full.

- DONE `[textdomain] msgid msgid_plural n`: msgid if n is 1, else msgid_plural, no newline added (the result without a catalogue). `ngettext_correct`
- DONE `n` as `strtoul` reads it: blanks and `+` in front. `ngettext_correct`
- DONE `-e`, `-E`, `-d textdomain`, `--`. `ngettext_correct`
- SYSTEM message catalogues: `TEXTDOMAIN TEXTDOMAINDIR LANGUAGE NLSPATH`, the locale's plural rule.
- DONE status 0; >0 for a wrong number of operands. `ngettext_correct`
- DONE 1.4 STDERR: one line for every failure, by the launcher (not proved; `fuzz.py` asserts it)
- PURPOSE C locale only.
