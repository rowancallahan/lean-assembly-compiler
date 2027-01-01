# basename (XCU basename; XCU 1.4; XBD 12)
Theorem: `basename_correct`. Page read in full; XCU 1.4 only its general rules; XBD 3 (pathname) NOT read.

- DONE only slashes give `/`; trailing slashes removed; everything up to the last slash removed. `basename_correct`
- DONE empty string gives an empty line (`.` or nothing is allowed); `//` gives `/` (implementation's choice).
- DONE suffix removed only if it ends the name and is not the whole of it; not found is no error. `basename_correct`
- DONE output is the result and a newline; exit 0, >0 for a wrong number of operands. `basename_correct`
- DONE 1.4: a first `--` is discarded (launcher; check.py `basename -- a/b`).
- DONE 1.4 STDERR: one line for a refusal (launcher; check.py `basename -Z`, `basename`). It does not say why.
- DONE signals: default.
- PURPOSE C locale only.
