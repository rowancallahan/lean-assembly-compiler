# cal (XCU cal, XSI; XCU 1.4)
Theorem: `cal_correct`. Page read in full up to APPLICATION USAGE.

- DONE `month year`, 1..12 and 1..9999, Julian to 2 Sep 1752, Gregorian from 14 Sep. `cal_correct` (output format unspecified)
- DONE exit 0 / >0.
- OPEN `year` alone: all twelve months. `cal 2027`. middle
- SYSTEM no operand: the current month (time, TZ). `cal`
- OPEN 1.4: a first `--` is discarded. `cal -- 1 2000`. small
- OPEN 1.4 STDERR: a diagnostic for every error. `cal 13 2000` is silent. small
- PURPOSE C locale only.
