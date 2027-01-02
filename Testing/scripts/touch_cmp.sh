#!/bin/bash
# touch_cmp.sh [DIR] : the files a new comparison code must edit (Testing/notes/TABLES.md, Part 2). Hand-written Lean
# (not generated code, not Testing/) that holds
#   chains: a per-code dispatch or case list on the cmp code: `if c = 1 then …`, `c = 1 ∨ c = 2`, a proof that
#           splits a `CmpOk`-style hypothesis by `rfl | rfl`, an unfolding of `cmpJ`/`cmpF`, C's compare word
#           (`== 1 then g4 0 5 6 8`), a per-code rule about `.ite 1` / `.ite 2`
#   bounds: a literal bound on the cmp word (`- 1 < 2`: C's range check and its mirror) or the token test
#           (`c = 23 ∨ c = 20`)
# and, separately, the files of the signed-IF special case (literal code 3, `sigS`): a new table row does not edit them.
# Nano/Run/A64Sem and ArmRA are excluded: their `if c = 1 then` is an ARM condition code / an RA item, not a cmp.
# Prints both lists and the counts (chains, bounds, union).
cd "${1:-.}" || exit 1
G='--include=*.lean'; X='Nano/Run/A64Sem|Nano/Run/ArmRA|Nano/SelfHost/SrcLink/|Nano/SelfHost/Cert/Defs|Nano/SelfHost/CertArm/|Nano/Expr/LeanC|^Testing/'
C=$(grep -rlE $G 'if (c|cmp) = 1 then|(^|[^∨] |\()(c|cmp) = 1 ∨ (c|cmp) = 2($|[^ ]| [^∨])|rcases (hcmp|hc12) with rfl \| rfl|\(hc : (cmp = 1 ∨ cmp = 2|CmpTab.CmpOk cmp)\) \(hbc|cmp_cases |unfold cmpJ at|unfold cmp[JF]; split|unfold cmpF$|unfold ifHd cmpJ|by_cases h : cmp = 1|== 1 then g4 0 5 6 8|\(\.ite [12] a b t e\)' Nano bridge/Bridge Arm Main | grep -vE "$X" | sort)
B=$(grep -rlE $G 'tg K.X \(i \+ 1\) - 1 < 2|\(hz : z - 1 < 2\)|c == 4 then \(if b - 1 < 2|c = 23 ∨ c = 20|if c = 23 then 1 else 2' Nano bridge/Bridge Arm Main | grep -vE "$X" | sort)
S=$(grep -rlE $G '\bcmpF 3\b|\bcmpJ 3\b|\bifHeadG 3\b|\bifHdM 3\b|\b(c|cm|cmp) ≠ 3\b|\bsigS\b' Nano bridge/Bridge Arm Main | grep -vE "$X" | sort)
echo "chains:"; echo "$C" | sed 's/^/  /'; echo "bounds (C range check, token test):"; echo "$B" | sed 's/^/  /'
echo "chains $(echo "$C" | grep -c .)  bounds $(echo "$B" | grep -c .)  union $( (echo "$C"; echo "$B") | sort -u | grep -c .)"
echo "signed-IF special case (code 3 / sigS by name; not edited for a new table row): $(echo "$S" | grep -c .) files"
