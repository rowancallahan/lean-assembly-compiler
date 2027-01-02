# Which features block the rejected programs (data of FEATURE_BLOCKERS.md, "Refresh 2026-12-27")

`blockers.csv`: one line per program nano rejects and Lean accepts, with ALL its blockers. Test data only, nothing here is built by lake.

    export BLW=<work dir> FPLEAN=<fp-lean checked out at 0abeea5>; mkdir -p $BLW/bk
    python3 stage.py $BLW/bl/res.json      # probe set, natural kernels, strictgaps and fun probes: verdicts, and the stage that rejects (2 min)
    git show origin/booksurvey3:Testing/notes/book_tries3/extract.py > $BLW/bk/extract.py
    git show origin/booksurvey3:Testing/notes/book_survey3.csv > $BLW/bk/s3.csv
    python3 $BLW/bk/extract.py $FPLEAN/examples $BLW/bk/decls.json
    python3 book_run.py; python3 book_sets.py     # the book: Lean elaborates it, blockers are read from the terms (1 min)
    python3 table.py                       # blockers.csv; the probes' blockers are assigned by hand in this file
