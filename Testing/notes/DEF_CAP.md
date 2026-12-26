# DEF_CAP: the parser's def cap, 512 -> 2048

Branch `keep_round1_defcap`, base `keep_round1_wave1` @ c96eac2c.

## Sizing (first step)

* No `Spec/` change. The cap is only in the compiled parser (`Nano/Parser/Par1.lean`) and its simulation proof
  (`Nano/Parser/ParInv*.lean`). `ParSpec`, `NumSpec`, `Compile`, `ExprSpec` have no cap.
* The cap is used in two ways: the check in `v127` (`h[12] < 512`) and the callee ids (row `j`, or `512 + p` for prim `p`;
  `v14`, `v15`, `v93`, `v104b`, `v123`).
* The def table is followed directly by the parameter-code list (4,096 entries for ALL defs together) and the shape
  table. The parameter list must grow with the cap: C has 381 defs and about 1,380 parameters (3.6 per def), so 4,096
  entries would become the real limit at about 1,100 defs.
* Next limit downstream: the ownership checker (`o38`, `Own.lean`) takes at most 4,096 defs. Gen and both translators
  index by buffer, with no def limit.
* Cost of the cap in words: 8 per def row + 4 parameter codes. 2,048 defs: +16,384 words (work buffer before the tokens
  185,408 -> 201,792). 4,096 defs: +40,960 words.
* Chosen: 2,048 defs, 8,192 parameter codes.
* Def numbering: `d2`, `d6`, `d8` of the generated layout block are used by nobody today. They become the cap, the
  parameter base and the parameter capacity, so C keeps its 381 defs and their numbers.
