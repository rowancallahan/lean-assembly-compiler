# Command line tools written for nano

Small tools as real x86-64 Linux programs: the source is in `tools/`, nano compiles it, `cli_x86.c` puts the code into a program with arguments and stdin.
They show what works from end to end, and which features a user misses first. Asked for by the owner, 2026-12-28.

    ./build.sh OUT          # nano compiles all tools into programs OUT/cat, OUT/grep, .. (no Lean needed)
    ./fuzz.py OUT 1500      # each against the GNU program, random inputs
    ./prove.sh              # each tool's theorem, in Lean

| tool | like | theorem (`proofs/`), for every input shorter than 2^64 bytes |
|---|---|---|
| `cat` | `cat` | the output is the input |
| `echo W ..` | `echo` without options | the words, one space between them, a newline |
| `upper` | `tr a-z A-Z` | the input with `cap` on every byte; twice = once |
| `rot13` | `tr A-Za-z N-ZA-Mn-za-m` | every letter turned by 13; **twice gives the text back** |
| `tr1 A B` | `tr A B`, one character each | every A is B, nothing else changes |
| `lines` | `wc -l` | digits and a newline, and the digits mean the number of newlines |
| `head1` | `head -n 1` | the first line with its newline, or everything if there is none |
| `bytesrev` | (none; compared with Python) | `List.reverse` |
| `grep W` | `grep -aF W` | **exactly the lines that contain W, in order, each with a newline** (W without 0 byte and newline) |

## What is proved and what is not
* The theorems are about the tool's source, read as Lean. That nano's compiled code computes the same is the compiler's theorem, which has conditions: enough memory, input up to 1 MiB, output below the buffer's capacity.
* `Testing/trialexport/prove.sh check` ties the two together for one program (nano's reading of this very text = Lean's `m`). Run by hand on all nine files on 2026-12-28: proved for each. Not joined to these theorems in one statement yet.
* **Not proved:** `cli_x86.c` (it builds the input block: every argument and a 0 byte, then stdin; and the exit status) and the run of the compiler itself.

## Limits
Input and arguments together up to 1 MiB, all read before anything is written (`yes | head` does not work); no files, only stdin; the only exit status a tool can choose is "the output is empty" (`grep`: 1).
`echo -n` prints `-n`. `grep` has no patterns yet; next: `*` and `?`, letters and digits.

## What was missing while writing them
nano refuses each of these; Lean accepts all (checked 2026-12-28 on the structures compiler):

| wanted | would help | instead |
|---|---|---|
| `x.map f`, `x.filter p`, `x.reverse`, `x ++ y`, `match x with \| [] \| b :: t` | every tool; the proofs would be a line each | a loop over an index |
| read a list that was built (`len o`, `rd o i`), and so `second (first x)` | `bytesrev`, `sort`, `uniq`, pipes in one program | a `Buf` and a second loop |
| a function that builds a list and does not take the input (`dec v o`) | the number printer in `lines` | pass the input along unused (LIST_PARAM.md) |
| `'a'`, `"text"` | all | numbers and comments |
| arithmetic on `UInt8` | `upper`, `rot13` | `UInt64` |
| `for b in x do ..` | all | a loop with a counter |
| exit status, error output, files, reading in pieces | `grep`, `cat FILE`, large inputs | the launcher; needs the memory design and `Spec` (owner) |

The first three are one subject, lists as ordinary values, and would remove most of the code here. That belongs to the memory decisions (MEMORY_IDEAS.md).
