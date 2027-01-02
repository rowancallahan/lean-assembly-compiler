/- Nano/Lexer/NameC: the DEF-NAME check `j10` (specification: `NameSpec.namesOk`, Nano/Lexer/NameSpec.lean; proof:
NameSound.lean), in nano source: on the desugared token words, the name after every `def` is rejected if it is
`inst` + a capital letter (`j4`), else hashed (`j1`) and looked up in the table of Lean's root names (`j9`,
NameTab.lean).  `t10` (Dsg.lean) returns nothing unless `j10 = 1`. -/
import Nano.Lexer.NameTab
namespace C
set_option linter.unusedVariables false

/-- the hash of the name whose words `(1 b)* 0` start at `i` -/
def j1 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, x, i, h => h
  | n + 1, x, i, h =>
    if bget x i == 1 then (if i + 1 < bsize x then j1 n x (i + 2) (h * 257 + bget x (i + 1)) else h) else h

/-- the index after the name whose words start at `i` -/
def j2 : Nat → Buf → UInt64 → UInt64
  | 0, x, i => i
  | n + 1, x, i =>
    if bget x i == 1 then (if i + 1 < bsize x then j2 n x (i + 2) else i + 1) else i + 1

/-- 1 if the name whose words start at `i` is `inst` + a capital letter (Lean's instance names: not in the table) -/
def j4 (x : Buf) (i : UInt64) : UInt64 :=
  if bget x i == 1 then (if bget x (i + 1) == 105 then (if bget x (i + 2) == 1 then (if bget x (i + 3) == 110 then
  (if bget x (i + 4) == 1 then (if bget x (i + 5) == 115 then (if bget x (i + 6) == 1 then (if bget x (i + 7) == 116 then
  (if bget x (i + 8) == 1 then (if 64 < bget x (i + 9) then (if bget x (i + 9) < 91 then 1 else 0) else 0) else 0)
  else 0) else 0) else 0) else 0) else 0) else 0) else 0) else 0

/-- the token walk from `i`: 1 if no def from there on has a root name -/
def j3 : Nat → Buf → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i =>
    if i < bsize x then
      (if bget x i == 5 then j3 n x (i + 9)
       else if bget x i == 14 then j3 n x (j2 16777216 x (i + 1))
       else if bget x i == 1 then
         (if bget x (i + 1) == 14 then (if j4 x (i + 2) == 1 then 0 else if j9 (j1 16777216 x (i + 2) 0) == 1 then 0 else j3 n x (i + 1))
          else j3 n x (i + 1))
       else j3 n x (i + 1))
    else 1

/-- **the def-name check** -/
def j10 (x : Buf) : UInt64 := if bsize x < 16777216 then j3 16777216 x 0 else 0

end C
