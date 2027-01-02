# What changed under the headline theorems between 52b8f82f and 8c5ecf9b

For the owner's review. Base: 52b8f82f (2026-12-13), the commit OWNER_REVIEW.md was written for. New: green 8c5ecf9b (2026-12-27).

**Result.** 577 definitions differ: 379 added, 98 changed, 100 removed. (Counting every name Lean generates: 5,777 constants reached before, 6,191 now.)
- **No file in `Spec/` or `Testing/x86/Spec/` changed.** The machine, `StartCorrect`, `memoryNeeded` and the package versions are the same.
- **Nothing in `bridge/` or `Main/` that these statements reach changed.** The six companion theorems (`nano_stop_*`, `nano_outcome*`) are new since then;
  they add five definitions: `Joint.Accepts`, `NanoMain.{CompileOutcome, EndsWith, StopsWith, capStatus}`.
- What changed is the language (section 1: which text is a program and what it means) and nano's own code (section 2).

**Read first** (they decide what an accepted program means, or when a run may stop):
1. `CmpTab.CmpOk`, `CmpTab.row`: comparison code 4 (`y < x`) is new. `NanoMain.ev`, the reference semantics, accepts it through `CmpOk`; its own text is
   unchanged, so a file diff of SemCore.lean shows nothing.
2. `Templates.sv`, `svF`, with `leafR`, `rightS`, `rightF`: a constant or one-word local as right operand is no longer pushed and has no room check.
3. `ExprSpec.{emit, emitAll, emitXs, iteX, natList}`: the Lean terms a program is said to mean.
4. `LexSpec.{step, kwTable, opTable, attrNames}`, `DsSpec.ds` and the new passes (`AscSpec`, `CtrSpec`, `FunSpec`, `OpSpec`, `PipeSpec`, `PropSpec`, `NameSpec`):
   which source text is accepted, and what it is rewritten to before parsing.
5. `NumSpec` (types of numerals): rewritten; 35 of its old definitions are gone.

**How it was made.** Both commits built; from the eight joint theorems both have (`nano_theorem`, `nano_close`, `nano_correct`, each also `_loaded`; `nano_correct_lean`,
`ev_exists`) and `compileC`, `NoCap`, `StartCorrect`, `memoryNeeded`, `Finishes`, `MainDenotes`, every constant reached through types and values was hashed (a theorem by its
statement only). "Changed": the elaborated type or value differs, also when only a definition it unfolds changed. A renamed definition shows as removed and
added. Names Lean generates are folded into their definition; a definition that only moved to another file is not listed.

**Not covered:** the compilers for ARM and x86-64 (`compileNano`, `compileNanoX86`) need builds on the other machines. By file: `Testing/x86/X86K` changed in 11
files (XTop, XTarget, XTrans, XSem and proofs), `Arm/apc/Blocks` in 2 (ArmDM +1 line, ArmDMRelease +10).

## 1. What nano's language means, and which programs it accepts

| file | added | changed | removed |
|---|---|---|---|
| Nano/Base/CmpTab.lean | – | 2: CmpTab.{CmpOk, row} | – |
| Nano/Expr/ExprSpec.lean | 2: ExprSpec.{iteC, lexN} | 5: ExprSpec.{emit, emitAll, emitXs, iteX, natList} | – |
| Nano/Lexer/AscSpec.lean | 6: AscSpec.{IDDEF, IDN, asc, ascHead, dsA, noAsc} | – | – |
| Nano/Lexer/CtrSpec.lean | 18: CtrSpec.{Parts, Parts.B1, Parts.P1, Parts.P2, Parts.b1, Parts.b2, Parts.mk, Parts.n, Parts.p1, Parts.p2, form, go, hdr, occ, parts, plus, tyT, upto} | – | – |
| Nano/Lexer/DsSpec.lean | 48: DsSpec.{EQ1, HOLE, MU2, ONE, Pat.or, ZERO, addArm2, addLits, armCode2, bnd, cell2, cgo, chainEnd, cls, cmpCore, cmpDs, cmpNeg, ctrDs, dollars, dsF, dsM, dsN, dsQ, dsS, dsW, holes, isCmp, isNew, isOpnd, isTwo, kOf, key2, lits, lvlEnd, noRw, noSwap, noWild, orCode, pat1, pat2, popD, popO, scan, seg, swap, wild, wname, zone} | 11: DsSpec.{LexesD, Pat, armCode, ds, ds0, dupOk, frame, go, noMatch, noNilLet, pat} | – |
| Nano/Lexer/FunSpec.lean | 17: FunSpec.{H2, H3, aft, bndr, chk, colon, ctors, dup, eqns, flat, fn, fnDs, hdK, isTy, res, row, tySeg} | – | – |
| Nano/Lexer/KwRes.lean | 2: KwRes.{resWords, reserved} | – | – |
| Nano/Lexer/LaySpec.lean | 9: LaySpec.{con, dotTok, nl, nlR, nlS, nlW, sites, topLe, wordNl} | 4: LaySpec.{go, layOk, opTok, word} | – |
| Nano/Lexer/Lex2Spec.lean | – | 4: LexSpec.{attrNames, kwTable, opTable, step} | 1: LexSpec.attrOnce |
| Nano/Lexer/NameData.lean | 33: NameSpec.{rootNames, rootChunk0–rootChunk31} | – | – |
| Nano/Lexer/NameSpec.lean | 6: NameSpec.{dn, keep, namesOk, nm, okT, skip} | – | – |
| Nano/Lexer/NlSpec.lean | 8: LexSpec.{LexesN, LexesS, LexesS.cons, LexesS.nil, LexesS.site, bal, cnt, lexS} | – | – |
| Nano/Lexer/OpSpec.lean | 16: OpSpec.{after, close, fn, fns, go, ident, kind, methods, mtag, named, noOp, ops, pop, sel, two, uop} | – | – |
| Nano/Lexer/PipeSpec.lean | 13: PipeSpec.{Fr, Fr.c, Fr.e, Fr.g, Fr.mk, Fr.pre, Fr.st, atomSt, cls, fin, go, noPipe, pipe} | – | – |
| Nano/Lexer/PropSpec.lean | 5: PropSpec.{fam, go, old, one, props} | – | – |
| Nano/Main/SemCore.lean | – | 1: NanoMain.ev | – |
| Nano/Parser/NumSpec.lean | 27: NumSpec.{T, T.ar, T.nat, T.num, T.u, T.um, branch, bufAt, ev, evs, fit, instDecidableEqT, isC, isId, isNil, join, natsD, nilN, nilOk, numN, opT, openN, openP, rl, ty, tys, waits} | 3: NumSpec.{nodes, numOkD, numOkP} | 35: NumSpec.{G, G.ar, G.d, G.mk, G.vs, R, R.app, R.ok, bind1, bindF, cmpG, col, colD, isL, lateOk, lateStep, leafL, leafW, leaves, letG, litE, litG, lw, markD, marked, mixIte, opl, post, reach, setW, shapeOk, spineLet, wl, wlF, wt} |
| Nano/Parser/ParSpec.lean | – | 7: ParSpec.{Ty.join, isU, okTag, pDef, pExpr, pLoop, tyMatch} | – |
| Nano/Run/NdSem.lean | 3: Templates.{leafJ, leafR, rightS} | 1: Templates.sv | – |
| Nano/SelfHost/Bridge/SemX.lean | 1: Templates.rightF | 1: Templates.svF | – |

## 2. nano's own code (`C.*`, the compiler as nano source)

| file | added | changed | removed |
|---|---|---|---|
| Nano/Codegen/Gen.lean | 9: C.{g71–g79} | 6: C.{g23, g31, g36–g38, g58} | – |
| Nano/Lexer/Dsg.lean | 96: C.{t23–t25, t27–t28, t30–t38, t40–t42, t44, t50–t58, t60–t67, t70–t72, t80, t90–t104, t112–t153} | 8: C.{t7–t12, t16, t20} | – |
| Nano/Lexer/Lay.lean | 7: C.{l21–l25, l27–l28} | 5: C.{l9–l10, l13, l16, s10} | – |
| Nano/Lexer/Lex2.lean | 10: C.{s43–s44, s81–s88} | 6: C.{s3–s5, s9, s16, s22} | 1: C.{s40} |
| Nano/Lexer/NameC.lean | 5: C.{j1–j4, j10} | – | – |
| Nano/Lexer/NameTab.lean | 3: C.{j5–j6, j9} | – | – |
| Nano/Main/Chain.lean | 1: C.{k14} | – | – |
| Nano/Ownership/Own.lean | 5: C.{o46–o50} | 10: C.{o13–o16, o26, o32–o33, o38–o39, o41} | – |
| Nano/Parser/NumC.lean | 25: C.{k2–k12, k15, u95–u97, u115–u117, u121–u127} | 2: C.{u10–u11} | 62: C.{u13–u14, u16–u18, u22–u26, u28–u29, u31–u33, u35–u36, u39–u61, u63–u66, u70–u73, u75–u76, u78–u89} |
| Nano/Parser/Par1.lean | 4: C.{d2, d6, d8, v211} | 22: C.v104b C.{d9, d11, v9–v10, v14–v15, v93–v94, v96, v99, v101, v108, v117, v123, v127, v133, v138, v200, v203, v210, y15} | 1: C.{v102} |
