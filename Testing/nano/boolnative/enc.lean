/- Testing/nano/boolnative/enc.lean: `Bool` as 0 / 1: a def on Bool and the def nano would make of it compute the same (BOOL_DESIGN.md, "Encoding").  Run: lean enc.lean -/
abbrev enc (c : Bool) : UInt64 := if c then 1 else 0
def I (a : UInt64) : UInt64 := a
-- the program / what the parser would get
def leap (y : UInt64) : Bool := y % 4 == 0 && y % 100 != 0 || y % 400 == 0
def leap' (y : UInt64) : UInt64 := if 1 == (if (if y % 4 == 0 then (if y % 100 == 0 then 0 else 1) else 0) == 1 then 1 else (if y % 400 == 0 then 1 else (0 : UInt64))) then I 1 else I 0
theorem leap_ok (y) : enc (leap y) = leap' y := by unfold leap leap' I enc; grind
def lt (a b : UInt64) : Bool := a < b
def lt' (a b : UInt64) : UInt64 := if a < b then I 1 else I 0
theorem lt_ok (a b) : enc (lt a b) = lt' a b := by unfold lt lt' I enc; grind
def f : Nat → UInt64 → Bool | 0, a => a == 1 | k + 1, a => a == 7 || f k (a + 1)
def f' : Nat → UInt64 → UInt64 | 0, a => if a == 1 then I 1 else I 0 | k + 1, a => if a == 7 then I 1 else f' k (a + 1)
theorem f_ok (n a) : enc (f n a) = f' n a := by induction n generalizing a with | zero => unfold f f' I enc; grind | succ n ih => unfold f f'; rw [← ih]; unfold I enc; grind
def g : Nat → Bool → UInt64 → Bool | 0, c, _ => c | n + 1, c, x => g n (!c && x < 3) (x + 1)
def g' : Nat → UInt64 → UInt64 → UInt64 | 0, c, _ => c | n + 1, c, x => g' n (if (if c == 1 then 0 else (if x < 3 then 1 else (0 : UInt64))) == 1 then I 1 else I 0) (x + 1)
theorem g_ok (n c x) : enc (g n c x) = g' n (enc c) x := by induction n generalizing c x with | zero => rfl | succ n ih => unfold g g'; rw [ih]; congr 1; unfold I enc; cases c <;> grind
def e (p q : Bool) : UInt64 := if p == q then 5 else 6
def e' (p q : UInt64) : UInt64 := if p == q then 5 else 6
theorem e_ok (p q) : e p q = e' (enc p) (enc q) := by cases p <;> cases q <;> rfl
#print axioms f_ok
#print axioms g_ok
