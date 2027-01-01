# expr (XCU expr, 1.4; XBD 12)
Theorem: `expr_correct` (proofs/expr.lean). Page read in full.

## Expression language
- DONE `| & = != < <= > >= + - * / %` with precedence, left to right, `( )` nested; `/ %` toward zero. `expr_correct`
- DONE string comparison in the C locale; numeric when both are integers (optional `-`, digits), 64 bits, beyond: status 3.
- DONE the result and a newline; `|` and `&` return their operand or 0, and nothing fails on a side they do not look at.
- DONE `:` matching, basic regular expression at the start of the string, binds tightest; count of bytes, or `\1`. `expr_correct`
- OPEN `:` with a calculated number as pattern, or as string where the pattern has `\( \)`: status 2 (in `spec`). `expr 11 + 1 : '\(1\)'`. small
- DONE a repeated group that can match empty takes a last empty round, as `sed` does (lib/Groups); GNU keeps the round before. `expr 11a : '[0-9]\(1*\)\{1,2\}a'` gives an empty line, GNU `1`. The text does not seem to decide: XBD 9.1 counts an empty string as longer than no match, and WG15 interpretation 9945-2-43.1 calls repeated empty matches ambiguous (both seen only as web search summaries; the pages could not be opened)
- DONE `length substr index match` as first word: unspecified by POSIX.

## Command line, errors
- DONE exit 0 / 1 (null or zero) / 2 (invalid). `expr_correct`
- DONE 1.4: a first `--` is discarded. `expr_correct`
- DONE a diagnostic for an error (one line, by the launcher, not proved).
- DONE 1.4 signals: default.
- PURPOSE C locale only.
- DONE `expr -- -- = --`: the launcher drops no `--` for expr; the tool does, once (its theorem).
