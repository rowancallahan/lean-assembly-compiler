# Back-references in grep and sed: plan (no code yet)

**Meaning.** `\N` matches the bytes that group N matched last, in this way of matching; a group without a match makes `\N` fail. Basic expressions only. `Fits` has no groups in it (a mark is the empty text; `lib/Groups` finds the places afterwards), so this is not free: the relation needs the groups' texts as an input and an output. Proposal: a second relation `FitsB` and a second matcher, used only for patterns that contain `\N`. `Fits`, the present matcher and all present theorems stay as they are; one lemma says that `FitsB` without `\N` is `Fits`.

**Matcher.** Backtracking with its own stack in a buffer, over all ways a match can go. grep stops at the first way that fits. sed and awk have to keep the best one (leftmost, longest, then each group from the left as long as possible), so they try all of them. Worst case exponential in the line length.

**Limit.** A step budget per line or per substitution, 2^26 steps and a bounded stack. When it is used up: message, status 2 (grep), 1 (sed); never "not selected". Theorem: the specified result, or this error. It must not be possible to reach it without `\N`.

**Proof.** The matcher is sound and complete for `FitsB` unless the budget runs out; for sed also that the way kept is the best. Estimate, my own time, not measured: grep 3-5 h, sed a further 3-5 h (priority of groups), awk little (no `\N` in extended expressions).

**Use.** 986 shell scripts under /usr, /etc and dpkg of this machine: 969 quoted `sed` arguments and 291 of `grep`, **0** with `\N` in the pattern (a rough text scan: misses scripts in variables and files). The suites' sorted list is the other source; I have not counted its cases.

# awk: the 22 mistakes of class a in suites_sorted.txt

Hours are estimates of my time.

| group | cases | hours | note |
|---|---|---|---|
| functions of one's own, `return` | 5 | 6-10 | call frames, arrays by reference |
| `RS` | 6 | 2-3 | one character, and paragraphs |
| `ARGC`, `ARGV` | 3 | 2-3 | with changing what is read |
| `getline`, `getline var` | 2 | 2-3 | current input only |
| `nextfile` | 1 | 0.5 | |
| program of `BEGIN` only reads no input | 1 | 0.5 | partly the launcher (SONNET-POSIX) |
| `%f`, `sqrt`, `atan2`, `srand` | 4 | 20+ | floating point; our numbers are whole. Own arithmetic in the tool, or a floating type in nano (not checked) |

Suggested order: `nextfile`, `RS`, `getline`, functions, `ARGV` (18 cases, about 13-20 h), all before back-references: used far more. Floating point is a decision of its own.
