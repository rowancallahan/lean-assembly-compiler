# Probe programs: input of Testing/scripts/probe_count.sh (Testing/notes/PROBES.md)

Test data only; nothing here is built by lake. Every file is given to nano and to Lean exactly as it is.

| folder | what | from |
|---|---|---|
| `book/` (21) | book functions as written in the book (`Nat`, `Bool`, no `def m`) | branch keep_round1_book-survey2, `Testing/notes/book_survey2/book/` |
| `book_u64/` (7) | the same functions after the smallest rewrite (`UInt64` + an entry `m`) | same branch, `book_u64/` |
| `feature/` (37) | one language feature per file | same branch, `probes/` (its note says 35; the folder has 37) |
| `ksw/` (1) | the banded alignment kernel | branch keep_round1_ksw, `Testing/nano/align/ksw/ksw.lean` |
| `narrow/` (432) | NANO_NARROWER's probes, `classes.txt` = `pNNN class` | `python3 Testing/nano/narrow/probe.py --dump Testing/nano/probeset/narrow` |
| `baseline.txt` | one line per probe: nano's and Lean's verdict on green 52b8f82f | `UPDATE_BASELINE=1 Testing/scripts/probe_count.sh` |

The script also counts `Testing/nano/v2self/examples/*.lean` (9) as the bucket `examples`.
To add a probe: put a `.lean` file into one of the folders (for `narrow/`, add it to `probe.py` and dump again), then
`UPDATE_BASELINE=1 Testing/scripts/probe_count.sh`.
