# third run of dup_unify.py: the three copies of `At.at` (`CallProbe.At.get` had no user: checked with a
# `@[deprecated]` build of Main and the root package)
R = "Nano/Run/"
GROUPS = [
    ("CallProbe.At.at", R + "Call.lean", [R + "Call.lean:CallProbe.At.get!", R + "StartRun.lean:Templates.At.get!"]),
]
