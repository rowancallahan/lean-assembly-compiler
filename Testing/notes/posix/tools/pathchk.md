# pathchk (XCU pathchk; XCU 1.4; XBD 12)
Theorem: `pathchk_correct`. Page read in full up to APPLICATION USAGE.

- DONE `-p`: longer than 255, a component longer than 14, a character outside `A-Za-z0-9._-`. `pathchk_correct`
- DONE `-P` with `-p`: empty name, component starting with `-`.
- DONE options grouped, `--`, at least one operand, nothing on stdout, exit 0 / >0.
- SYSTEM checks against the file system (no `-p`, also `-P` alone): PATH_MAX, NAME_MAX, searchable directories. `pathchk a` is 1.
- OPEN a diagnostic for EACH failing operand, naming it and the error. `pathchk -p 'a b'` is silent. small
- OPEN diagnostic for wrong options and no operand. `pathchk -q a`. small
- PURPOSE C locale only.
