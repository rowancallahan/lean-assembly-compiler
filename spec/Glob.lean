-- SPDX-License-Identifier: GPL-2.0-only
import Prompt
/-! # What nano/glob.lean has to give: the names that a word with `*` or `?` finds, as `Shell.found` says, not in order yet -/
namespace Glob
/-- the pattern as it stands on the tape: 1 is a `*`, 2 a `?`; every other byte is itself -/
def pattern (p : Text) : List (UInt8 × Bool) := p.map fun b => if b = 1 then (42, false) else if b = 2 then (63, false) else (b, true)
def fitting (p n : Text) : Bool := Shell.fits ((pattern p).map fun (b, q) => (Prompt.capital b, q)) (n.map Prompt.capital) ∧ (n.head? = some 46 → p.head? = some 46)
def found (dir p t : Text) : List Text := ((Prompt.namesIn t).filter (fitting p)).map (dir ++ ·)
/-- 1: nothing is found; 2: a name begins with `-`, and the script has to stop; 0, and the names, each with a newline -/
def spec (dir p t : Text) : Text := let l := found dir p t; if l = [] then [1] else if l.any (·.head? = some 45) then [2] else 0 :: l.flatMap (· ++ [10])
end Glob
