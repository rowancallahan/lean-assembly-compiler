"""dotted8.py : declared names with a dot, or in a namespace, whose last part Lean reserves for an earlier def (`foo.eq_1`).  See attack.py."""
M = "\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1))\n"; G = "def g (a b : UInt64) : UInt64 := "
SUF = "eq_1 eq_2 eq_def eq_unfold induct induct_unfolding mutual_induct fun_cases fun_cases_unfolding match_1 congr_simp hcongr_1 hinj inj injEq sizeOf_spec enumToBitVec _hyg _unsafe_rec _unary _f rec recOn mk x foo add".split()
D = {"def": "def NAME (a : UInt64) : UInt64 := a + 1\n", "loop": "def NAME : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => NAME n (a + 1)\n"}
def ideas():
    I = {"dotted def": [], "suffix in a namespace": [], "dotted use": []}
    for s in SUF + ["foo"]:
        for k, d in D.items():
            for w, pre in (("alone", ""), ("after foo", "def foo (a : UInt64) : UInt64 := a\n"), ("after loop foo", "def foo : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => foo n (a + 1)\n")):
                for p in ("foo.", "_root_.", "_root_.foo.", "a."): I["dotted def"].append((f"{p}{s} {k} {w}", pre + d.replace("NAME", p + s) + G + "a + b" + M))
                for ns in ("N1", "Foo12"): I["suffix in a namespace"].append((f"{ns}.{s} {k} {w}", f"namespace {ns}\n" + pre + d.replace("NAME", s) + G + "a + b" + M + f"end {ns}\n"))
        I["dotted use"] += [(f"foo.{s} {e}", "def foo (a : UInt64) : UInt64 := a\n" + G + e.replace("E", "foo." + s) + M) for e in ("E a", "E", "let z := E; a", "foo a + E")]
    return I
