import T8
run_meta t8pick "B" (fun i => (i % 3 == 1 && i > 979) || (i % 3 == 2 && i > 1016))
