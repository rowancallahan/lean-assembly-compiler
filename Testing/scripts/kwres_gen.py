#!/usr/bin/env python3
"""kwres_gen.py [--check] : the reserved words of Nano/Lexer/KwRes.lean (`KwRes.resWords`) and C's table of them
(`C.s83`, Nano/Lexer/Lex2.lean), from the one list WORDS below.  Without an argument: print both Lean blocks.
--check: exit 1 unless both files contain exactly these blocks.

WORDS: every word of Lean 4.37.0's token table (`Lean.Parser.getTokenTable` after `import Lean`, the words of
[A-Za-z_][A-Za-z0-9_']*) that plain `lean` (no import, as nano's programs) rejects as a `let` name, as a parameter
name and as a def name (Testing/notes/LEX_KEYWORDS.md), minus the words nano's lexer already treats (`def let if then
else end namespace section open private`, `have`: the same token as `let`, and `fun`, `structure`, `where`: their own tokens, kwTable) and the three the desugaring reads (`match with _`: DsSpec.noMatch, holes), plus
`rfl`: no token, but Lean rejects it as a def name, as a pattern and as the whole body of a def (FE_FUN.md), and
`true`, `false`: names in Lean, but the constructors of `Bool` (Testing/notes/BOOL_DESIGN.md): a local with such a name changes
what the pattern `true` means.
CHECKED, added to them: names that are no keywords, but that Lean refuses in some places."""
import os, sys

WORDS = """Prop Sort StateRefT Type abbrev add_decl_doc assert_not_exists assert_not_imported at attribute axiom bif
binder_predicate break builtin_cbv_simproc builtin_cbv_simproc_decl builtin_dsimproc builtin_dsimproc_decl
builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl by by_elab calc catch cbv_eval
cbv_simproc cbv_simproc_decl class coinductive coinductive_fixpoint continue dbg_trace declare_bitwise_int_theorems
declare_bitwise_uint_theorems declare_decidable_int_quantifiers declare_decidable_uint_quantifiers
declare_int_theorems declare_simp_like_tactic declare_syntax_cat declare_uint_theorems
decreasing_by deprecated_module deprecated_syntax do docs_to_verso dsimproc dsimproc_decl elab elab_rules
eval_prec eval_prio example exists export extends finally for forall from generalizing grind_annotated
grind_pattern grind_propagator haveI hiding idbg import in include include_str inductive_fixpoint
inferInstanceAs infix infixl infixr init_grind_norm init_quot initialize instance leading_parser letI let_delayed
let_expr let_fun let_tmp local logNamedError logNamedErrorAt logNamedWarning logNamedWarningAt macro macro_rules
match_expr matches max_prec meta mod_cast monotonicity_by mut mutual nat_lit no_index nofun nomatch noncomputable
nonrec norm_cast_add_elim notation omit opaque partial partial_fixpoint postfix prefix protected public recall
recommended_spelling register_error_explanation register_sym_dsimp register_sym_simp register_tactic_tag renaming
repeat return rfl run_cmd run_elab run_meta scoped seal set_library_suggestions set_option show show_term show_term_elab
simproc simproc_decl sorry suffices syntax tactic_alt tactic_extension tactic_name tactic_tag
termination_by theorem throwNamedError throwNamedErrorAt trailing_parser try unif_hint universe unless unlock_limits
unsafe unseal until using variable while with_weak_namespace without_expected_type""".split()

# Ordinary names that Lean 4.37.0 refuses in SOME (the three with `enumToBitVec`: only 4.35) of the places where a program binds a name.  Refused everywhere: narrower on purpose.  Found by trying every identifier
# in the string and name literals of Lean's source (15,755) in 16 positions (Testing/notes/LEX_KEYWORDS.md, section "Names Lean checks").
CHECKED = """_hyg _root_ _unsafe_rec enumToBitVec enumToBitVec_le eq_iff_enumToBitVec_eq rec given requires ensures throws""".split()
WORDS += CHECKED

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def pk(w, i):
    return sum(ord(c) << (8 * j) for j, c in enumerate(w[i:i + 8]))


def spec_block():
    rows = [f"[{', '.join(str(ord(c)) for c in w)}]{',' if k + 1 < len(WORDS) else ']'}  -- {w}" for k, w in enumerate(WORDS)]
    return "def resWords : List (List UInt8) :=\n  [" + "\n   ".join(rows) + "\n"


def code_block():
    """C.s83 d a b c f = the sum of the parts s85, s86, ...: a part tests the words of some lengths, one 0/1 summand
    per word (words of one length may share their first 8 bytes); parts below 4000 bytes, as C's other defs"""
    groups = []
    for L in sorted({len(w) for w in WORDS}):
        arms = []
        for w in [w for w in WORDS if len(w) == L]:
            inner = "1"
            for v, k in reversed([("b", pk(w, 8)), ("c", pk(w, 16)), ("f", pk(w, 24))][:(L - 1) // 8]):
                inner = f"if {v} == {k} then {inner} else 0"
            arms.append(f"(if a == {pk(w, 0)} then {inner} else 0)")
        groups.append(f"d == {L} then\n    " + " +\n    ".join(arms))
    parts, cur = [], []
    for g in groups:
        if cur and sum(len(x) for x in cur + [g]) > 3500:
            parts.append(cur); cur = []
        cur.append(g)
    parts.append(cur)
    out = []
    for i, gs in enumerate(parts):
        out.append(f"def s{85 + i} (d a b c f : UInt64) : UInt64 :=\n  if " + "\n  else if ".join(gs) + "\n  else 0\n")
    out.append("def s83 (d a b c f : UInt64) : UInt64 := " +
               " + ".join(f"s{85 + i} d a b c f" for i in range(len(parts))) + "\n")
    return "\n".join(out)


if __name__ == "__main__":
    assert len(set(WORDS)) == len(WORDS) and max(len(w) for w in WORDS) <= 40   # the code compares the length and 32 bytes: a longer word also refuses names that differ only after them
    if sys.argv[1:] == ["--check"]:
        ok = spec_block() in open(f"{R}/Nano/Lexer/KwRes.lean").read() and code_block() in open(f"{R}/Nano/Lexer/Lex2.lean").read()
        print(f"kwres_gen: {len(WORDS)} words; KwRes.resWords and C.s83 {'match' if ok else 'DIFFER from'} the list")
        sys.exit(0 if ok else 1)
    print(spec_block()); print(code_block())
