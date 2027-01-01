# expr (XCU expr, 1.4; XBD 12)
Theorem: `expr_correct` (proofs/expr.lean). Page read in full.

## Expression language
- DONE one operator: `| & = != < <= > >= + - * / %` on two words; `/ %` toward zero. `expr_correct`
- DONE string comparison in the C locale; numeric when both are integers (optional `-`, digits). `expr_correct`
- DONE `( word )`; result followed by a newline; `|` and `&` return their operand or 0.
- OPEN several operators, precedence, left associativity. `expr 1 + 2 + 3` (6). middle
- OPEN parentheses round any expression, nested. `expr \( 1 + 2 \) \* 3` (9). middle, with the line above
- OPEN `:` matching, anchored basic regular expression, count or `\1`. `expr abc : 'a.*'` (3). large (lib/Pat, Groups)
- OPEN integers of the signed long range (here < 2^40, factors < 2^32). `expr 1099511627776 + 1`. middle
- DONE `length substr index match` as first word: unspecified by POSIX.

## Command line, errors
- DONE exit 0 / 1 (null or zero) / 2 (invalid). `expr_correct`
- OPEN 1.4: a first `--` is discarded. `expr -- 1` (1). small
- OPEN 1.4 STDERR: a diagnostic for every error. `expr 1 / 0` is silent. small (needs stderr from the tool)
- DONE 1.4 signals: default.
- PURPOSE C locale only.
