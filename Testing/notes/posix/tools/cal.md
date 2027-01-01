# cal (XCU cal, XSI; XCU 1.4)
Theorem: `cal_correct`. Page read in full up to APPLICATION USAGE.

- DONE `month year`, 1..12 and 1..9999, Julian to 2 Sep 1752, Gregorian from 14 Sep. `cal_correct` (output format unspecified)
- DONE exit 0 / >0.
- DONE `year` alone: all twelve months. `cal_correct`
- SYSTEM no operand: the current month (time, TZ). `cal`
- DONE 1.4: a first `--` is discarded. `cal_correct`
- DONE a diagnostic for an error (one line, by the launcher, not proved).
- PURPOSE C locale only.
