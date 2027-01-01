# What the owner should review (state: 2026-12-27, the batch after wave1 a2e0c40e)

`Spec/` and the headline theorem did not change in this wave. What did change are the files below: rules the proofs
*follow* but do not *check against Lean*. If a rule here differs from Lean, every proof still passes and nano gives a
different meaning. That happened once (first row). Compare against base 52b8f82f with
`git diff 52b8f82f HEAD -- <file>`, on this commit.

## 1. Rule files that changed, most important first

| File | Size | What it decides | What to look for |
|---|---|---|---|
| **reading a list that the program built** (`READ_BUILT.md`): `Nano/Parser/ParSpec.lean` | 12 added, 2 changed | `bltSig`, `bltNd`, `pApp`: OLD: `rd`, `len`, `len'` take the input only. NEW: if the arguments do not fit so, a `List UInt8` in its place: `rd o i` = `bget o i &&& 255`, `len o`, `len' o` = `bsize o`, marked by a pair with one field. One `#guard` turned round: `def g (z : List UInt8) (a : List UInt8) := rd a 0` is accepted now | the mask: `put` keeps whole words, so every way out of a list needs it (table in `READ_BUILT.md`) |
| the same: `Nano/Parser/NumSpec.lean` | 1 changed | `ty`, `.pair cs`: OLD: `tys x cs`. NEW: with one field `tys .u cs`: the 255 and the index are `UInt64` | no source text gives a pair with one field |
| the same: `Nano/Expr/ExprSpec.lean` | 10 added | `Na.blt p args`: `annot` reads the three marked trees back, `emit` writes `rd`, `len`, `len'` with the list as argument | does the term say what the source said? |
| **`Bytes`, a new word of the prelude** (`READ_BUILT.md`): `Nano/Main/Prelude.lean` | 1 line | `abbrev Bytes := List UInt8`. A def's first `List UInt8` is the program's input; written `Bytes` it is a list that the program built. Lean sees no difference | **you may want another name.** User programs may no longer use `Bytes` as a name: they are refused, not changed |
| the same: `Nano/Lexer/BytSpec.lean`, new; `Lex2Spec` (`kwTable`), `DsSpec.ds` | 25 lines; 1; 1 added | `Bytes` is the word 4. `byts`, the last step of `ds`: 4 becomes `List UInt8`, and the word `def` (1) becomes 21 if `Bytes` is the first list in its head, but not in `m`. OLD: `ds` ended with `TypSpec.tyDs`. NEW: `(TypSpec.tyDs a).bind BytSpec.byts` | a text without `Bytes` is unchanged (`has`) |
| the same: `Nano/Parser/ParSpec.lean` | 1 added, 5 changed | `okTag` has 4; `okTagM` is `okTag` and 21, for `tokens`; `pDef`: a def may start with 21; then `stateKinds u`, `bindSlots 0 u` with `u = true`. OLD: always `false`. `u` is the old flag "the input has been seen" | with `u = true` no parameter is the input, so a wrong 21 can only make a program refused |
| the same: `FunSpec.isTy`, `TypSpec.fldTy`, `TypSpec.plainTy` | 1 line each | 4 is a word of a type; as the type of a field it is the list | |
| the same: `Nano/Expr/TypeRec.lean` | 3 added, 1 changed | `FieldTy.bytes`, its word 4. `Describes.program`: OLD: `ds ws = some lo`. NEW: `ds ws = BytSpec.byts lo`: `lo` is the program before the word `Bytes` is replaced | the record of a field written `Bytes` says so |
| `Nano/Lexer/DsSpec.lean` | 610 lines, was 184 | rewrites nicer syntax into simple syntax, in fixed stages | Does a rewrite join two things Lean types separately? The two-value `match` did (`match 5 - 7, b with`, fixed). Read `armCode2`, `cmpDs`, the or-pattern code, `dsS`, `dsW`, `holes`. |
| `Nano/Lexer/PipeSpec.lean` | 133, new | `<|`, `$`, `|>` | precedence; what is rejected on purpose (listed in its header) |
| `Nano/Lexer/NlSpec.lean`, `LaySpec.lean` | 53 new, 302 (was 228) | where a `let` without `;` ends | rule NL: line and column cases |
| `Nano/Lexer/KwRes.lean` | 185, new, generated | the 167 words that can't be names | a missing word lets nano accept what Lean rejects |
| `Nano/Lexer/Lex2Spec.lean` | 253, was 235 | the symbol table | `tags_distinct` proves no two symbols clash |
| the same, repaired 2026-12-29: `LexSpec.step` | 1 changed | a word directly followed by `%` is refused, as before one followed by `!` | Lean has 35 words that end in `%`: `value_of%b` is the value of `b`. OLD: nano read `value_of`, `%`, `b` and compiled the remainder, a **wrong value**. NEW: refused, whatever the word; `a%b` needs a space (`a %b`); `(a)%b`, `5%b`, `p.1%b` stay. No list of words, so it also holds for words that Lean gets later |
| the same, less strict 2026-12-29: `LexSpec.pctW` | 5 added | `a%b` is accepted if the name has at most 3 bytes or a digit in it | Lean's words that end in `%` (34, with `import Lean` 36) all have at least 4 letters and no digit; `wordtok.py` reads them from Lean's table |
| the same, repaired 2026-12-29: `LexSpec.opTable` | 2 entries | `<-` and `:=~` are words of their own, and nano refuses them (84, 85 in `PropSpec.one`) | they are tokens of Lean. OLD: `if a<-b` was read as `a < -b` and `:=~~~a` as `:= ~~~a`: wrong accepts. NEW: refused; a space makes them right |
| `Nano/Lexer/FunSpec.lean`, repaired 2026-12-29: `isFun` | 1 added, 2 changed | what may stand in the place of `fun` | OLD: every word numbered above 71, so also `=`, `structure`, `where`: `def k : UInt64 → UInt64 := = a => a + 1` was accepted. NEW: `fun` and `λ` only |
| `Nano/Lexer/DsSpec.lean`, repaired 2026-12-29: `first` | 4 added, 1 changed | a text starts with `def`, `structure`, `inductive`, or a `namespace`, `section` or `end` line | OLD: not checked. nano writes `inductive Bool ..` in front of a text that needs it, and names before the first declaration became constructors of it: `x y def g ..` was accepted. NEW: refused |
| `Nano/Parser/ParSpec.lean` | about 20 lines | a shift amount can be any expression; the input can't be the value of an `if` or `let` | binds as in Lean; old and new lines in `ACCEPT.md` |
| `Nano/Parser/NumSpec.lean` | 185, was 257 | when a plain number is a `UInt64` | one simple rule, and a separate check at the end (`openP`) that refuses `let v : UInt64 := match b + 1 with …`; the header states it and `NUM_RULE.md` argues why it is sound. It describes Lean 4.35.0-rc3 as tested, not proved: rerun its tests after a Lean update |
| the same: `isAt`, and `ParSpec.kindOf` | 3 lines | which defs are nano's own identity functions: by their name (`@…`, `&`), no longer by the body `a`; old and new text in `OPTION_DESIGN.md` | can a user write a name that begins with `@` or `&`? (No: `Lex2Spec`.) Does every stage that writes such a def give it such a name? (`AscSpec.IDN`, `IDK`; `TypSpec.BID`, `LID`, `n`) |
| `Nano/Lexer/PropSpec.lean` | 50, new | `=` `≠` `≤` `≥` `∧` `∨` `¬` in `if` conditions become `==` `!=` `<=` `>=` `&&` `\|\|` `!` | are the seven pairs right (small theorems in the file say so); a mixture of `&&` with `∧` must be refused, because the two group differently (`FE_PROP.md`) |
| `Nano/Base/CmpTab.lean` (`row`, `CmpOk`) | 1 row | **the meaning of `>`**: comparison code 4 is `b < a`, the machine branch is `bltu` with the operands exchanged. `Sem` reads this table | the row: `sem` is `y < x`, `swap` is true. Code 3, a signed `<`, is still no source comparison (`CmpOk`) |
| the rest of `>` (`FE_GT.md`): `DsSpec` `cmpCore`, `isNew`, `cls`, `scan`, `kOf`, `cgo`; `ParSpec` `okTag`, `pExpr`; `ExprSpec` `iteX`, `iteC` | about 40 lines, shorter than before | `a > b` stays `>` (before: both sides xor-ed with 2^64 - 1 and compared with `<`); `a <= b` is still "not `a > b`" | the operands stay in the order of the source; `iteX` writes `b < a`, which is what Lean's `a > b` unfolds to |
| **lists taken apart** (`LISTS.md`): `Nano/Lexer/LstSpec.lean`, new; `Lex2Spec.opTable`, `DsSpec.dsM` | 186 lines, 90 of them rules; 1 entry; 1 changed | `\| [] => Z \| b :: t => S` becomes `\| 0 => Z \| %n + 1 => S` with the list `%x` and the index `%i` next to the count: `b.toUInt64` is `rd %x %i`, `g t` is `g %n %x (%i + 1)`, `g y` is `g (len' y) y 0`. `::` is the token 86. OLD: `b :: t` was two `:` and refused | `body`: can `b`, `t` or the matched name stand anywhere without being refused (`hid`)? Is the list's place in a call found right (`skip`, `names`)? The names `%n`, `%x`, `%i` cannot be written in a text. `LstThm.loop_eq` proves once for all bodies that such a loop is the recursion on the list; that Lean reads the text as that recursion is tested. A text without `::` is unchanged (first line of `lst`) |
| `Nano/Lexer/CtrSpec.lean` | 106, new | `def f (n : Nat) … := match n with \| 0 => … \| k + 1 => …` becomes the clause form | names: `n` may not occur in an arm, and a predecessor with the name of another parameter is refused (`occ`, `hdr`; `COUNTER.md`); `hdr`: are names, types and patterns in the right order |
| **the loop counter at any place** (`COUNTER.md`): `Nano/Parser/ParSpec.lean` | 63 added, 17 removed | `DefI.cj` is the counter's place in the source; `mv` and `fr` move the counter from the first place to that one and back; `isLoop`, `armPre`, `cntOk`; changed: `pDef`, `pApp`, `pCallDef` | `mv j (x :: xs)` = the first `j` of `xs`, then `x`, then the rest. Which `Nat` is the counter: see the next rows (since part 3a of `NAT_STEP3.md` there may be several) |
| the same: `Nano/Expr/ExprSpec.lean` | 10 added, 9 removed | the Lean term has the parameters in the order of the source: type, `fun`s, calls, self-calls (`mv d.cj`, `mv cx.j`) | the index of the counter's variable in `emitDef`: `bs.length - 1 - di.cj` |
| the same: `Nano/Lexer/FunSpec.lean` (`hasNat`), `DsSpec.lean` (`plusP`) | 6 and 7 added | which defs are loops and which clause is the step clause, now that `Nat`, `0` and `k + 1` need not come first | `hasNat`: a type that is only `Nat`, before an `→` |
| the same: `Nano/Lexer/TypSpec.lean` (`pre`, `clause`, `isLp`, `top`) | 21 added, 9 removed | the types stage of structures reads loops with the counter at any place (last section of `STRUCT_NATIVE.md`) | `clause`: the names before and after the counter's pattern get the types without the counter's place, `cs.eraseIdx n0.length` |
| the same: `bridge/Bridge/Gen/Prog.lean` | 58 added, 46 removed | how a loop is stored: `genDef`, `loopShape`, `isSelf`, `callArgs`, `remapH`, `zIx`, `sIx` | next section |
| **`Nat` as a type, part 3a** (`NAT_STEP3.md`): `Nano/Parser/ParSpec.lean` | 31 added, 18 removed | a parameter or a result may be a `Nat`; two `Nat`s may be compared; `let k := 3` makes `k` a `Nat` (`tyLet`); with several `Nat`s the counter of a loop is the one at the place of `0` and `k + 1` (`cntAt`, `pDef`) | nothing may let a `Nat` stand where a `UInt64` is wanted or the reverse: read `Ty.join`, `tyMatch`, `tyOk`, `tyLet`, `isNum` and the condition of `if` in `pExpr`. In a recursive call the counter's place takes only the clause's own `k` (`pApp`, unchanged). `Sh.pairN`: a tuple with a `Nat` is still refused |
| the same: `Nano/Parser/NumSpec.lean` | 44 added, 57 removed | `Nat` leaves this rule; it only says where a plain number may still wait for its type | `T`, `fit`, `join`, `opT`: the five types became four; the condition for `let` and for the right operand is unchanged |
| the same: `Nano/Expr/ExprSpec.lean` | 17 added, 32 removed | `natE` reads from the types of variables and calls whether a comparison or a `let` in the Lean term is one of `Nat`s; before, the number rule gave a list | `natE` must say yes for exactly the values that Lean types as `Nat`. The step `terms` compares the terms with Lean's own |
| **the `n` of `\| n + 1` as a value, part 3b** (`NAT_STEP3.md`): `ParSpec.lean` (`pAtom`), `ExprSpec.lean` (`findSlot`) | 1 changed, 1 added | a loop's counter may be read in the step clause: slot 0, a `Nat` | `pApp` is unchanged and comes first: in a recursive call the counter's place takes only the name itself. `findSlot`: the nearest binder with this slot, so the predecessor and not the parameter |
| **`let k : Nat := e`, part 3d** (`NAT_STEP3.md`): `Nano/Lexer/AscSpec.lean` | 27 added, 14 removed | becomes a call of a second identity function, `&`, for `Nat` | `ascHead`: `: UInt64` gives `@`, `: Nat` gives `&`; `dsA`: a def is put in front exactly if its `let` occurs |
| **a `Nat` in a tuple or a structure, part 3c** (`NAT_STEP3.md`): `ParSpec` | 3 added, 8 removed | the refusals of a tuple with a `Nat` go | `tyShape`: a plain number in a tuple is still a `UInt64` |
| the same: `ExprSpec` (`expP`) | 6 added, 1 removed | the Lean term of a tuple asks a `Nat` field's value for a `Nat` | `terms` compares the terms with Lean's own |
| the same: `Nano/Lexer/TypSpec.lean` | 25 added, 23 removed | `Nat` has its own type code; every value of a `Nat` field is an argument of `&`, so that the parser refuses a `UInt64` there | `wrap`, `opn`, `shut`, `cflds`, `tyDs`; that no way to build a structure forgets the `&` |
| **a definition that the headline statements mention**: `Nano/Expr/TypeRec.lean` | see below | a structure's declaration may have a field of type `Nat` | next section |
| `Nano/Lexer/AscSpec.lean` | 54, new | `let x : UInt64 := e` | becomes a call of an identity function that no user can name |
| the same, 2026-12-29: `(8 : UInt64)`, `(3 : Nat)` | 19 added, 14 removed | a number with its type is a call of the same identity functions | text below |
| `Nano/Parser/NumSpec.lean`, 2026-12-29: `br`, `known`, `nilIf` | 14 added | `let g := if c then f x else []` is accepted: Lean takes the type of `[]` from the other branch | text below |
| **types whose constructors have fields, and `Option`** (`OPTION_DESIGN.md`): `TypSpec` 152 added, 42 removed; `DotSpec` 55, 11; `DsSpec` 27, 2; a few in `CtrSpec`, `PrjSpec`, `LaySpec`, `AscSpec` | 258 lines added | a value is the constructor's number and all fields, unused ones 0; `Option T` is such a type, in front of the program | the table in `STRUCT_REVIEW.md`; first `conA`/`conZ`, `arm`, `clets`: a mistake there is a wrong value |
| the same, repaired 2026-12-29: `TypSpec.zeroW` | 4 lines added, 8 removed | the value of a field that a constructor leaves out | before, a `Buf`, `Nat` or list field of `none` counted as a `UInt64` in the arm of `some` (a wrong accept, `OPTION_DESIGN.md`); now each 0 has its declared type, and `Buf` and lists are refused |
| `Nano/Lexer/OpSpec.lean` | 171, new | `-a`, `~~~a`, `UInt64.add a b`, `max`, `min` | operand order; what `-a` turns into |
| `Nano/Lexer/FunSpec.lean` | 156, new | `def f : T → U := fun x => …` and definitions by cases become plain definitions | are names and types paired in the right order; which names a pattern may bind |
| `Nano/Lexer/NameSpec.lean`, `NameData.lean` | 45 new; 2,108 new, generated | names Lean already uses can't be defined | read the 45 lines; the data is a list made by Lean, plus `bgetN` and `bsetN` by hand: names of nano's own helpers in the term (`ACCEPT.md`) |
| `Nano/SelfHost/Bridge/SemX.lean` (`svF`, `stF`, `rightF`), `Nano/Run/NdSem.lean` (`leafR`) and `sv`, `st`, `rightS` | about 10 lines | how much memory a program is said to need | old and new side by side in `CODE_LIMIT.md`; `AuditSpace.spaceC_ex1_eq` went from 16777328 to 16777320 bytes |
| `Nano/Expr/ExprSpec.lean` | 8 lines | `emitXs` reads text with the new `let` rule | uses `lexN` |

**`isAt` / `kindOf`, 2026-12-29, old and new text** (why: `OPTION_DESIGN.md`, "A RULE WAS CHANGED: `NumSpec.isAt`"):
```lean
-- old
def isId : Nd → Bool | .loc 0 1 => true | _ => false                                          -- NumSpec
def isAt (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => isId d.body                 -- NumSpec
  { id := defs.length, npw, nslots := nx, kind := 0, nres := res.width, body := b }           -- ParSpec.pDef, a def that is no loop
-- new
def isAt (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => d.kind == 2 && d.nres == 1  -- NumSpec
def kindOf (name : List Nat) : Nat := if name.headD 0 = 64 ∨ name.headD 0 = 38 then 2 else 0  -- ParSpec
  { id := defs.length, npw, nslots := nx, kind := kindOf name, nres := res.width, body := b }
```

**Three rules made less strict, 2026-12-29, old and new text.** Tests against Lean: `numrule/run.sh` (modes `TYPED`, `nil`; planted mistakes `cast`, `nil`), `fuzz/wordtok.py` (planted: `percent`, `four`).
```lean
-- LexSpec.step, old
            else if rest.head? == some 33 || rest.head? == some 37 then none
-- new
def pctW (w : List UInt8) : Bool := decide (3 < w.length) && !w.any isD
            else if rest.head? == some 33 || (rest.head? == some 37 && pctW w) then none

-- AscSpec, old: `ascHead r` for `14 .. 8 k 9` (a name, `: UInt64 :=` or `: Nat :=`), called by `asc` and `noAsc` after the token `let`
-- new: the first word `x` and the last token `z` are arguments, and there are two places
def asc1 (a r : List UInt64) := if a = [2] then ascHead 14 9 r else if a = [6] then ascHead 5 7 r else none   -- `let` name `: T :=`, `(` number `: T )`
      else (asc f r2 st).map fun o => 6 :: i ++ n ++ 7 :: o                                                    -- `(8 : UInt64)` becomes `(@ 8)`

-- NumSpec.nilN, old
  | .letE s _ v b => !(rl f v).any isNil || (isNil v && (nodes f b).any (bufAt s))
-- new
def br : Nat → Nd → List Nd | f + 1, .ite _ _ _ t e => br f t ++ br f e | _, e => [e]
def known : Nd → Bool | .loc .. | .call .. => true | .prim p _ => p != 5 | _ => false
def nilIf (f : Nat) (v : Nd) : Bool := (br f v).all (fun l => isNil l || known l) && (br f v).any known
  | .letE s _ v b => !(rl f v).any isNil || (isNil v && (nodes f b).any (bufAt s)) || nilIf f v
```
Still refused although Lean accepts them: `let y := (let z := a; z + 1)` without a type (after the desugaring it looks like a `match`, and there Lean's answer depends on the text around it, `NUM_RULE.md`);
`let (p, q) := (b, bnew)`; a type on anything but a number, `(a + 1 : UInt64)`; `[]` in every branch.

**`NoCap` after part 3a.** Its name, the pinned headline and its definition are unchanged: no value of type `Nat` can reach 2^64 in step 3 (numbers in the text, lengths, copies of these; no arithmetic).
Step 4 brings operators on `Nat`. Then the definition grows by "no number reached 2^64", and the definitions report will show that. The owner agreed to it on 2026-12-28; `MUST_FIX_NAT_64BIT.md` stays open.

**`TypeRec` in part 3c: old and new text.** The headline statements speak about the declared types through these definitions, so their meaning grows; for a program without a `Nat` field it is the same. `encoding` stays undefined.

| | old | new |
|---|---|---|
| `FieldTy` | `u64`, `buf`, `list`, `named`, `option` | the same and `nat` |
| `FieldTy.words` | five cases | the same and `.nat => [35]`, the word `Nat` |
| `fieldTy` | | the same and `35 :: _ => .nat` |
| `fieldSh` | `… else if c < 4 then .uw else match rs[c - 4]? …` | `… else if c = 4 then .nt else if c < 5 then .uw else match rs[c - 5]? …` |
| `Helpers` | `∃ a b c, p = (a: IDDEF) ++ (b: BDEF) ++ (c: LDEF)` | `∃ a d b c, p = (a: IDDEF) ++ (d: IDDEFK) ++ (b: BDEF) ++ (c: LDEF)` |

**A loop at place `c`: why it means the same as in Lean.** nano's term for `def f (xs) (n : Nat) (ys) : R` with the arms `Z` and `S` is
`fun xs n ys => Nat.casesOn n Z (fun k => S)`, where `S` calls `f` itself. con-leche has no recursive defs, so what is stored is
`fun xs n ys => Nat.rec (fun xs ys => Z) (fun k ih xs ys => S with "f xs' k ys'" replaced by "ih xs' ys'") n xs ys`.
The motive is the function of the *other* parameters, so a self-call may change them, as in the source. Two equations are proved about
the stored value: `f xs 0 ys = Z` and `f xs (k + 1) ys = S`, with `S` as written, that is, with calls of `f`. By induction on the counter
only one function satisfies both; Lean's `f` satisfies them because they are its own two clauses. So both are the same function, for every `c`. The proof needs
that `Z` and `S` do not use `n` itself (the parser refuses it) and that every call of `f` in `S` has `c` arguments and then `k` (`selfOk`, proved
for every accepted program). For `c = 0` this is the loop from before. Not proved, only tested: that Lean elaborates the text to this function.

What stands behind these rules today: tests only. The `terms` step compares nano's term with Lean's own for 12,560
functions (0 different), and fuzzing compares outputs. Programs of a shape nobody generated are not covered.

## 2. Known gaps
* Plain numbers: no program is known any more that nano accepts and Lean rejects. The last pattern (a `let` with a written type
  whose value is a `match` on something with a plain number in it) is refused: 2,160 of 56,644 grid programs before, 0 now.
  This rests on tests; new syntax can open a new hole, so each new form gets a row in `grid.py`.
* **Accepted means covered.** The headline assumes `emitXs src = .ok o`. Until this batch the compiler accepted some programs
  without such a term. Now `emitXs_of_compile` proves there always is one (`ACCEPT.md`). The comments in `Main/Joint.lean`
  that call the assumption "the compiler accepts the source" were wrong before; they are yours to change.
* Lean gives up on some very large programs that nano compiles, such as an `else if` chain with 200 branches ("maximum
  recursion depth"). This is Lean's size limit, not another meaning (`STRICT_GAPS.md`).
  There are two such default settings: `maxRecDepth` (512) and `synthInstance.maxSize` (128). Smallest case found: a condition with 64 nested `∧`; nano compiles it, plain `lean` refuses it, and with the setting raised Lean gives the
  same values. Default chosen until you say otherwise: nano gets no nesting limit of its own. So "nano accepts it, so plain `lean` accepts it" holds only up to these settings (`COMPILER_LIMITS.md` section 4).
* **The compiler stops on programs with many matches or types.** More than 34 `match`es on numbers in the whole program, 23 on an enum, 21 on an `Option`, 30 structures or 15 enums: it stops with status -1 and gives no code. It never gives
  wrong code there. Cause: each match or type takes a block of 16 MB of work memory that is not freed (these numbers are for 896 MB; with 1,900 MB it is 97 matches). Full table: `COMPILER_LIMITS.md`.
* **nano rejects valid programs.** Most common: `let s := if c then 0 else 1`, used later as a `UInt64`. Writing
  `let s : UInt64 := …` fixes most of them. `@[simp]` and `@[reducible]` are refused. About 1 harmless def name in 2,000 is
  refused, because the check for Lean's own names compares short hashes.
* `Testing/TRUST.md` changed on 2026-12-27 with the number rule; you have not reviewed that text.

## 3. Coming next, not on green yet
- `keep_round1_structnative`: structures. 416 trusted lines, 326 of them in `Nano/Lexer/TypSpec.lean`; read
  `STRUCT_REVIEW.md` on that branch first. A structure is read as nested pairs of its fields (decision 1 below).
- `keep_round1_trialexport`: an optional tool that proves, per program, that nano's text computes the user's own Lean
  function. Its statements `CodeComputes` and `RightOrStops` need a review before anyone relies on them.
  With enums: nano stores a constructor as its number and does not test the last arm of a `match`. So per def the tool proves `f' (enc x) = enc (f x)` for every value `x`
  of the user's types, not for all numbers (for a number that is no constructor it can be false). The theorem about `m` has no such limit: `m` takes and gives lists of bytes.

## 4. Decisions waiting for the owner
1. **The encoding of structures and enums. MUST BE SETTLED BY THE OWNER** (`MUST_FIX_TYPE_ENCODING.md`). Allowed for now
   (2026-12-28): a structure is a pair of its fields and an enum a number, with a type record per declared type whose
   encoding is `undefined`.
2. **Output space.** An output longer than the caller's block is written past its end, with a success status. Either
   callers must always give 2 MiB (then `nano_outcome_full` applies), or nano gets the length and stops
   (`Spec/` change; recommended for later). `Testing/notes/CLEAN_STOP.md` section 5.
3. **A headline that starts from "the compiler accepts this"** instead of `emitXs`: `nano_theorem_compiled`, a proposal next to
   the unchanged `nano_theorem`. Both side by side in `ACCEPT.md`.
4. **The x86 output limit of 2 MiB** is a number in the clean-stop theorems. `Testing/notes/CODE_LIMIT.md`.
5. **8-bit jumps on x86** would make x86 code about 22% smaller, but change the decoder in the proposed x86 Spec file.
6. **The x86 Spec file** (`Testing/x86/Spec/X86/Kraken.lean`) is still a proposal.
7. **Numbers over 64 bits. MUST BE DONE LATER:** `Testing/notes/MUST_FIX_NAT_64BIT.md`. Allowed for now (2026-12-28): a program may stop
   when any value on the way is over 64 bits, even if the result is small.
8. **Texts inside the code** (for the time when `Spec/` is reorganized; nothing is built). A constant text could cost about one code byte per character (estimate) if the program read it from its own
   code. Today: 68 bytes per character on RISC-V and 128 on x86-64 with one `put` each, 9 and 15.5 with eight characters packed into a number. The theorems allow reading code only on RISC-V, where the start
   condition puts the code bytes into the memory that loads use. *Kraken x86-64:* code and data memory are two maps, and `X86Executable` says only that the code map has a byte there. It would have to say also that
   the data memory holds the same byte at that address (`state.core.data.dmem[a]? = state.code a`). *DeepMind ARM:* `ArmDMExecutable` says only `canExec`; it would have to say `canRead` too.
   On both this asks more of the loader (code pages readable, as Linux maps them by default), so each headline would hold for fewer start states. Without the change texts stay numbers in the code.
   *Possible shape: an option of the compiler, off by default.* Off: the bytes and all theorems are today's, `LoaderMaps` is unchanged and texts are packed numbers. On: the texts lie behind the code, and only that
   second compile function gets a second theorem, with one more premise (the code can be read, and reading gives its bytes). Who does not use it assumes nothing more. The inside of `puts` is one hidden def, so it can be exchanged.
