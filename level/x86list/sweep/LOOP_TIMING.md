<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Does the box's own time limit end every loop, reliably?

All 23 of `thin.json`'s candidates that came back "time is over" (short backward jumps: `eb eb`,
`66 71`/`73`/`79`/`7d`, `f2 71`/`73`/`79`/`7d`/`eb`, `f3 71`/`73`/`79`/`7d`/`eb`, `48 71`/`73`/
`79`/`7d`/`eb`, and two double-prefixed forms) timed individually, one at a time, from outside
the box (Python's own clock around each `m.do()` call):

**Every one stopped between 10.34s and 10.48s.** SANDBOX.md says the limit is "10 seconds for a
command" — this matches, with a small, consistent margin for the request/response round trip
itself. **None came anywhere near the client's own 60-second read limit** (`machine.py`'s
`do(limit=60)`); the earlier "looked hung for 20+ minutes" report on a 150-candidate batch was
the ordinary cost of several such loops landing in the same batch, at ~10.4s apiece, not any
single candidate escaping the box's timer. No candidate in this review has ever needed the
client's own limit instead of the box's — if one ever does, that is the finding to report at once,
not this.
