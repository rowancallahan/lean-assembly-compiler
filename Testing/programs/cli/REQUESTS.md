# A design for the 83: the program answers with a plan (nothing here is built)

The program stays a function from bytes to bytes; nano, `Spec` and the compiler do not change. Its input also holds what the launcher asked the system **before**. Its output is a list of **requests**, which the launcher carries out **after**.

**Theorem:** "for these arguments and these answers, exactly these requests, in this order". **Not proved, and to be said in every table:** that the answers are true, that they still are when the requests run, and what the requests do.

## Questions and answers
In the header: `-- asks: stat args`, `list args`, `time`, `uname`, `user`, `env`, `cwd`. The answers stand behind the arguments, in the order of the header. Numbers are 8 bytes, texts 4 bytes of length and the bytes, high byte first, as files are now.

* `stat`: 0 (there is none) or 1; type, mode, links, user, group, size, time, device, number; the names of user and group; where a link points to. Links are not followed.
* `list`: the number of names in a directory, and the names in the order of their bytes; the launcher sorts, so that one directory has one answer.
* `time`: seconds since 1970, and the offset of the zone. The rest: texts.

## Requests
One letter, then its texts and numbers.

| letter | meaning | letter | meaning |
|---|---|---|---|
| `o` `e` | bytes to stdout, stderr | `w` `a` | write, append to a file: name, mode, bytes |
| `u` `R` | remove a file, an empty directory | `d` `f` | make a directory, a fifo: name, mode |
| `m` `y` | rename; copy a file (the launcher copies, so 1 MiB is no limit) | `l` `s` | link, symbolic link |
| `c` `n` `t` | mode; owner and group; times | `k` `z` | send a signal; wait N seconds |
| `X` | become this program with this environment: the last request | `r` | run it, wait, its status is an answer in the next round |
| `q` | **another round:** a state, and new questions | `x` | exit status, the last request |

If a request fails, the launcher writes `TOOL: NAME: reason` on stderr, goes on, and the exit status is 1. After `q` the program is called again with its state, the results of its requests and the new answers. So `rm -r` lists one directory at a time and removes it on the way back. What is proved is each step; that it ends is a second theorem (a measure that gets smaller), if wanted. At most 10,000 rounds, then a stop.

## Care
* A path in a request must be an operand, or lie below one: operand, `/`, names without `..`. Everything else stops the launcher before it does anything: it checks the whole list first.
* Work below a directory goes through its open descriptor (`openat`, no links followed), so a directory that is exchanged for a link in between leads nowhere else.
* `PLAN=1` prints the requests and does nothing. That is also what is fuzzed first.
* All tests of `rm`, `mv`, `cp`, `chmod` and the like: two equal trees in fresh temporary directories, the real tool in one, ours in the other, then compare the trees, output and status. Not as root where it can be avoided. `kill` only sends to processes the test itself started.

## What it opens

| | how many | which |
|---|---|---|
| requests, one round (`cp mv rm chmod -R` ..: rounds) | 13 | `chgrp chmod chown cp link ln mkdir mkfifo mv rm rmdir touch unlink` |
| questions | 16 | `date df du env find getconf id locale logname ls pwd readlink realpath tty uname who` |
| starting programs, signals, waiting | 8 | `kill nice nohup renice sleep time timeout xargs` |
| needs a question or request of its own, little use | 5 | `fuser ipcrm ipcs logger ps` |
| open, but the work is a file format | 11 | `admin delta get localedef man pax prs rmdel sact unget val` |
| **stays closed** | 30 | state of the shell: `alias bg cd command fc fg hash jobs read type ulimit umask unalias wait newgrp`; terminal, printer, network: `lp mailx mesg stty tabs talk tput uucp uustat uux write`; other people's services: `at batch crontab sccs` |

It also completes tools that are done in part: `tee FILE`, `split`, `csplit`, `uudecode` and `uuencode` with files, `test -f`, `cal` and `pr` with today's date, messages on stderr for all.

## Order
1. The launcher with `PLAN=1` and the check of paths; `mkdir rmdir unlink link ln touch rm mv cp` without `-r`; `tee`. The proofs are short: a list of names becomes a list of requests.
2. `pwd uname id logname date env readlink ls`: here the work is the format (`ls -l`, `date +FORMAT`).
3. Rounds: `rm -r`, `cp -r`, `chmod -R`, `du`, `find`. 4. Programs: `env CMD`, `nice`, `nohup`, `xargs`.

**What hurts:** a list of requests is a nested list of texts, and nano has only the one flat buffer; every program writes lengths by hand, and a length must be known before the bytes. A closing 0 byte instead of a length would do for names, not for contents.
**To decide:** is a plan theorem worth its name to the owner, when the part that touches the disk is C? And may the launcher grow to about 400 lines of unproved C?

# Requests to the compiler (found while writing tools; none blocks)
Lean accepts each of these, nano refuses it; tried on 2026-12-30.

* **A number beside a shift:** "nano cannot see the type of the number `1`".

      def f (c : UInt64) (b : Buf) : UInt64 := bget b (bsize b - 1 + (c >>> 6))
      def f (c : UInt64) (b : Buf) : UInt64 := bget b 0 ||| (1 <<< (c &&& 63))

  Instead: `c / 64`; `let u : UInt64 := 1` first. Accepted: `bget b (c >>> 6)`, `bsize b - 1 + c / 64`.
* **A type that contains itself**, for a tree, and **functions that call each other**:

      inductive Expr where
        | num (n : UInt64)
        | add (a b : Expr)

      mutual
        def expr : Nat → List UInt8 → UInt64 → UInt64
          | 0, x, i => i
          | n + 1, x, i => let j := atom n x i; if rd x j == 43 then expr n x (j + 1) else j
        def atom : Nat → List UInt8 → UInt64 → UInt64
          | 0, x, i => i
          | n + 1, x, i => if rd x i == 40 then expr n x (i + 1) + 1 else i + 1
      end

  Instead: the tree as numbers in a buffer (`lib/Pat.lean`; each such tree needs a proof that the numbers stand for the tree, for patterns about 250 lines), and one function with one more argument that says which of the two it is. For the parser of `awk` (expressions, statements, both in each other) this is the main work.
* **The reason of a refusal in a long program:** `Testing/nano/why` runs out of work memory on `tools/sed.lean` with its libraries (41 KB), which nano itself compiles.
* **At most 249 numbers in the `let`s of one function, and a structure costs more than its fields.** One argument and 249 lines `let x1 : UInt64 := x0 + 1` are accepted, 250 are not. A `let` that is a structure with n fields costs n + (2 + 3 + .. + n):

      structure P where
        a : UInt64
        b : UInt64
        c : UInt64
        d : UInt64
        e : UInt64
      def g (x : UInt64) : P := { a := x, b := x, c := x, d := x, e := x }
      def f (x : UInt64) : UInt64 :=
        let p := g x
        let p := g p.a
        ..                      -- 13 such lines are accepted, 14 are not (19 numbers each)
        p.a

  Measured: 62 lines for 2 fields, 31 for 3, 13 for 5, 5 for 8. nano then stops with empty output and no message. The state of `awk` has 3 fields and its answer 5 more, so its interpreter is cut into many small functions, and each needs a theorem of its own. Two things would help: a structure that costs n, and a message that names the function.
