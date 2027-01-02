/- Nano/Lexer/NlSpec: **the lexer's specification with newline-separated `let`** (`let x := e` without `;`, the body
on a new line: Lean's `optSemicolon`).  `LexesN x t`: the text `x` lexes to the token words `t`.
* A text whose token words (`LexSpec.Lexes`) have as many `;` as `let` tokens (`bal`) has no `let` without `;`
  (every `;` closes one `let`: rule S of Nano/Lexer/LaySpec.lean), and its token words are those.
* Any other text has those token words with one more `;` token (13) before each token that starts the body of a
  `let` without `;` (`LexesS` at `LaySpec.sites x`: rule NL of LaySpec, Lean's layout).  Every such start must be
  the start of a token.
`C.s10` (Nano/Lexer/Lay.lean) is sound for it (`s10_sound`, Nano/Lexer/NlSound.lean).  Trusted, as Lex2Spec. -/
import Nano.Lexer.LaySpec
namespace LexSpec

/-- as many `;` (13) as `let` (2) tokens among the token words (fuel `f`; `m`: inside an identifier `14 (1 b)* 0` or a text `88 (1 b)* 0`;
a numeral is `5` and 8 value words) -/
def cnt : Nat → List UInt64 → Bool → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | _ + 1, [], _, a, b => a == b
  | f + 1, k :: r, true, a, b => if k = 0 then cnt f r false a b else cnt f r.tail true a b
  | f + 1, k :: r, false, a, b =>
    if k = 5 then cnt f (r.drop 8) false a b
    else if k = 14 ∨ k = 88 then cnt f r true a b
    else if k = 2 then cnt f r false (a + 1) b
    else if k = 13 then cnt f r false a (b + 1)
    else cnt f r false a b

/-- every `let` has its `;` (token words up to 2^24, the desugar stage's bound) -/
def bal (t : List UInt64) : Bool := cnt 16777216 t false 0 0

/-- `Lexes` with a `;` token (13) before the token that starts at each byte offset of `s` (offsets in text order;
`n`: the length of the whole text, so the offset of the rest `l` is `n - l.length`) -/
inductive LexesS (n : Nat) : List Nat → List UInt8 → List UInt64 → Prop
  | nil : LexesS n [] [] []
  | site {i s l t} : (i + l.length = n) → LexesS n s l t → LexesS n (i :: s) l (13 :: t)
  | cons {s l e r t} : (∀ i, s.head? = some i → i + l.length ≠ n) → step l = some (e, r) → LexesS n s r t →
      LexesS n s l (e ++ t)

/-- `LexesS`, computed (fuel `f`) -/
def lexS (n : Nat) : Nat → List Nat → List UInt8 → Option (List UInt64)
  | 0, _, _ => none
  | f + 1, s, l =>
    if s.head?.any (fun i => i + l.length == n) then (lexS n f s.tail l).map (13 :: ·)
    else match l with
      | [] => if s.isEmpty then some [] else none
      | c :: r => (step (c :: r)).bind fun p => (lexS n f s p.2).map (p.1 ++ ·)

/-- **the token words of a text** -/
def LexesN (x : List UInt8) (t : List UInt64) : Prop :=
  ∃ t0, Lexes x t0 ∧ if bal t0 then t = t0 else LexesS x.length (LaySpec.sites x) x t

/-- a text whose token words are balanced has those token words -/
theorem lexesN_bal {x : List UInt8} {t : List UInt64} (h : Lexes x t) (hb : bal t = true) : LexesN x t :=
  ⟨t, h, by rw [hb]; rfl⟩

end LexSpec
