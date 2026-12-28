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
| `headn N` | `head -n N` | the first N lines, N as the digits say |
| `uniq` | `uniq` | the lines without those that equal the line before; no two equal lines in a row are left |
| `glob P` | `grep` with `.*` for `*` and `.` for `?` | **exactly the lines with a piece that fits the pattern**, `Fits` in four short rules |
| `grep W` | `grep -aF W` | **exactly the lines that contain W, in order, each with a newline** (W without 0 byte and newline) |

## What is proved and what is not
* The theorems are about the tool's source, read as Lean. That nano's compiled code computes the same is the compiler's theorem, which has conditions: enough memory, input up to 1 MiB, output below the buffer's capacity.
* `Testing/trialexport/prove.sh check` ties the two together for one program (nano's reading of this very text = Lean's `m`). Run by hand on the first nine files on 2026-12-28: proved for each. Not joined to these theorems in one statement yet.
* **Not proved:** `cli_x86.c` (it builds the input block: every argument and a 0 byte, then stdin; and the exit status) and the run of the compiler itself.

## Limits
Input and arguments together up to 1 MiB, all read before anything is written (`yes | head` does not work); no files, only what the launcher passes on. A tool's header says what it wants: `-- stdin: yes`, `-- files: 2`
(the last two arguments are file names; `-` is stdin), `-- status: first` (its first output byte is the exit status), `-- empty: 1` (status 1 if the output is empty).
`echo -n` prints `-n`. `grep` takes a plain word; patterns are in `glob`.

## What was missing while writing them
nano refuses each of these; Lean accepts all (checked 2026-12-28 on the structures compiler):

| wanted | would help | instead |
|---|---|---|
| `x.map f`, `x.filter p`, `x.reverse`, `x ++ y`, `match x with \| [] \| b :: t` | every tool; the proofs would be a line each | a loop over an index |
| read a list that was built (`len o`, `rd o i`), and so `second (first x)` | `bytesrev`, `sort`, `uniq`, pipes in one program | a `Buf` and a second loop |
| a function that builds a list and does not take the input (`dec v o`) | the number printer in `lines` | pass the input along unused (LIST_PARAM.md) |
| `'a'`, `"text"` | all | numbers and comments |
| arithmetic on `UInt8` | `upper`, `rot13` | `UInt64` |
| `len' x + 1` as the count of a loop | `uniq` (without it the first version lost a last line without newline; the fuzzer found it) | the end of the input in a def of its own |
| `for b in x do ..` | all | a loop with a counter |
| error output, writing files, reading in pieces | `tee`, `split`, large inputs | exit status and input files: the launcher. The rest needs the memory design and `Spec` (owner) |

The first three are one subject, lists as ordinary values, and would remove most of the code here. That belongs to the memory decisions (MEMORY_IDEAS.md).
