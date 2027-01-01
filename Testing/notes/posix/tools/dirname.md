# dirname (XCU dirname; XCU 1.4; XBD 12)
Theorem: `dirname_correct`. Page read in full; XCU 1.4 only its general rules; XBD 3 (pathname) NOT read.

- DONE trailing slashes that are not leading do not count; no slash or empty string: `.`. `dirname_correct`
- DONE the directory of the last name, `/` for a name in the root or only slashes; `..` is never removed; no look at the file system. `dirname_correct`
- DONE redundant slashes before the last name removed (left open). `//` gives `/`.
- DONE output with newline; exit 0, >0 for a wrong number of operands. `dirname_correct`
- OPEN 1.4: a first `--` is discarded. `dirname -- a/b` gives 1. small
- OPEN 1.4 STDERR: a diagnostic for a wrong number of operands. `dirname` is silent. small (needs stderr from the tool)
- DONE signals: default.
- PURPOSE C locale only.
