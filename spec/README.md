<!-- SPDX-License-Identifier: GPL-2.0-only -->
# What has to be read
The theorems say that the programs do what these definitions say. Whether that is what you want, only reading them can tell. Lines are counted up to the first theorem of a file; the paths of nano are at its fixed commit.

| what | where | lines |
|---|---|---|
| keys, command line, answers, picture | `Session.lean` | 267 |
| what is at a path, volumes | `Volumes.lean` | 60 |
| a directory as text | `Listing.lean` | 51 |
| `find`: all below a directory | `Find.lean` | 37 |
| FAT32: `vol`, `find`, `file` | nano, `Testing/programs/drivers/proofs/fat.lean`, line 1 to 57 | 57 |
| `hex` | `Hex.lean` | 15 |
| `sha256sum`, after FIPS 180-4 | `Sha256.lean` | 49 |
| `cat`, `echo` | nano, `Testing/programs/cli/proofs/cat.lean`, and `join` in `echo.lean` | 3, 5 |
| `grep` | `grep.lean` there | 22 |
| `cmp` | `Cmp.lean` | 19 |
| `du`, for a list of `ls` or `find` | `Du.lean` | 26 |
| `help` | the table in `Session.lean`, which is also where the command line finds its tools | |
| `head`, `tail` | `head.lean`, `tail.lean` there | 10, 22 |
| `sort` | `sort.lean` there | 13 |
| `strings` | `strings.lean` there | 15 |
| `wc` | `wc.lean` there | 19 |
| lines, options and numbers, which the tools share | the definitions in `Text.lean`, `Opts.lean`, `Num.lean`, `Number.lean`, `Skip.lean`, `Print.lean`, `Sort.lean` there | |
| the letters | `fonts.py` makes them from nano's font files | |
