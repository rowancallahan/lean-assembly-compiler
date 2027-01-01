# ngettext (XCU gettext and ngettext; XCU 1.4; XBD 12)
Theorem: `ngettext_correct`. Page read in full.

- DONE `[textdomain] msgid msgid_plural n`: msgid if n is 1, else msgid_plural, no newline added (the result without a catalogue). `ngettext_correct`
- DONE without `-e` or `-E`, whether escapes are processed is unspecified: we do not.
- OPEN `n` is read as by `strtoul`: blanks and `+` in front are allowed. `ngettext a b +1` (a; we write b). small
- OPEN `-e`: C escapes in both texts. `ngettext -e 'a\t' b 1`. small
- OPEN `-E`: no escapes. `ngettext -E a b 1`. small
- OPEN `-d textdomain`. `ngettext -d m a b 1`. small (without catalogues it changes nothing)
- OPEN `--` ends the options. `ngettext -- d a b 1` (with three operands it works only because `--` counts as the domain). small
- SYSTEM message catalogues: `TEXTDOMAIN TEXTDOMAINDIR LANGUAGE NLSPATH`, the locale's plural rule.
- DONE status 0; >0 for a wrong number of operands. `ngettext_correct`
- OPEN 1.4 STDERR: a diagnostic for every error. `ngettext a b` is silent. small (needs stderr from the tool)
- PURPOSE C locale only.
