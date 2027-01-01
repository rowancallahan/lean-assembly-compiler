# expr (XCU expr, 1.4; XBD 12)
Theorem: `expr_correct` (proofs/expr.lean). Page read in full.

## Expression language
- DONE `| & = != < <= > >= + - * / %` with precedence, left to right, `( )` nested; `/ %` toward zero. `expr_correct`
- DONE string comparison in the C locale; numeric when both are integers (optional `-`, digits), 64 bits, beyond: status 3.
- DONE the result and a newline; `|` and `&` return their operand or 0, and nothing fails on a side they do not look at.
- OPEN `:` matching, anchored basic regular expression, count or `\1`. `expr abc : 'a.*'` (3). large (lib/Pat, Groups)
- DONE `length substr index match` as first word: unspecified by POSIX.

## Command line, errors
- DONE exit 0 / 1 (null or zero) / 2 (invalid). `expr_correct`
- DONE 1.4: a first `--` is discarded. `expr_correct`
- DONE a diagnostic for an error (one line, by the launcher, not proved).
- DONE 1.4 signals: default.
- PURPOSE C locale only.
- OPEN (launcher, SONNET-POSIX) the launcher drops a first `--` and the tool drops another: `expr -- -- = --` is refused. small
