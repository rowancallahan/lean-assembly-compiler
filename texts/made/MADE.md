<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `Programs.made`, proved for `words`

`made` (`code/Calls86.lean`) says that nano's compiler for x86-64, the Lean function, gives the program that is in the image. `sandbox/made.sh` only runs it.

    sandbox/build.sh OUT ../nano                 # writes OUT/s/words.x86 (needs the mingw compiler for its last step only)
    git worktree add --detach ../membound 7b6031dde931cfe172d1f35b5895adffc9941978
    texts/made/run.sh OUT/made sandbox/words.lean OUT/s/words.x86 ../nano ../membound      # 85 seconds, 6.2 GB
    texts/made/faults.sh OUT/faults sandbox/words.lean OUT/s/words.x86 ../nano ../membound

## Proved (`End.lean`, `Made.made`)
`compileNanoX86 (SrcC.mk src) = some ⟨code, ..⟩`, where `src` is the bytes of the text and `code` the bytes of `words.x86` (both compared with the files by the kernel). Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`.

## How
Each of the compiler's stages is one theorem by `decide +kernel`, with its result written out. The parser and the translator keep their words in lists that the kernel cannot run through; `../membound` has copies of both on a tree, proved to be the same functions.

## Measured for `words` (534 bytes of text, 369 tokens, 2080 bytes of code)
| stage | seconds | peak memory |
|---|--:|--:|
| `o41` (ownership) | 22 | 6.2 GB |
| `s10` (lexer) | 13 | 4.4 GB |
| `y16` (parser) | 13 | 3.3 GB |
| `l10`, `t10`, `e124` (translator) | 8 each | 3.5 GB |
| `u10`, `e70`, `e72` | 9 in sum | 2.9 GB |

About 2 GB of each figure is what Lean has loaded before it starts.

## Not yet
Not tied into `Use.lean`: `Made.made` and `Texts.programs` are built in different files from the same files on disk. The other five texts: see below.
