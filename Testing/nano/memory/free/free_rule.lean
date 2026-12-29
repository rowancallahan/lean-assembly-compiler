/- free_rule.lean OUTDIR: the checks of the ownership stage (the ownership check `C.o41`, the check of the scopes `C.w33` on each def) on programs with a `free` placed by hand (the parser never writes one): each wrong one is refused, its right
twin accepted.  Their words go to OUTDIR, for left.lean (free_rule.py).  Run: cd Main && lake env lean --run ../Testing/nano/memory/free/free_rule.lean OUTDIR -/
import Nano.Ownership.Drop
import Nano.Parser.ParSpec
open ParSpec
abbrev new : Nd := .prim 5 []
abbrev push (a x : Nd) : Nd := .prim 9 [a, x]
abbrev size (a : Nd) : Nd := .prim 6 [a]
abbrev get (a i : Nd) : Nd := .prim 7 [a, i]
abbrev free (a : Nd) : Nd := .prim 10 [a]
abbrev v (s : Nat) (w : Nat := 1) : Nd := .loc s w
abbrev c (x : UInt64) : Nd := .const x
abbrev le (s : Nat) (a b : Nd) (w : Nat := 1) : Nd := .letE s w a b
/-- `rd inp 0 == 0`, as a condition -/
abbrev iff0 (t e : Nd) : Nd := .ite 1 (.prim 2 [c 0]) (c 0) t e
def main1 (b : Nd) (id : Nat := 0) : DefA := ⟨id, 0, 8, 0, 1, b⟩
def fn (npw nres : Nat) (b : Nd) (kind : Nat := 0) : DefA := ⟨0, npw, 8, kind, nres, b⟩
abbrev one : Nd := push new (c 7)
/-- name, wrong, right -/
def T : List (String × List DefA × List DefA) := [
 ("twice", [main1 (le 0 one (le 1 (free (v 0)) (le 2 (free (v 0)) new)))], [main1 (le 0 one (le 1 (free (v 0)) new))]),
 ("read_after", [main1 (le 0 one (le 1 (free (v 0)) (le 2 (size (v 0)) (push new (v 2)))))], [main1 (le 0 one (le 2 (size (v 0)) (le 1 (free (v 0)) (push new (v 2)))))]),
 ("written_after", [main1 (le 0 one (le 1 (free (v 0)) (push (v 0) (c 1))))], [main1 (le 0 one (le 1 (free (v 0)) (push new (c 1))))]),
 ("in_one_branch_then_used", [main1 (le 0 one (le 1 (iff0 (free (v 0)) (c 0)) (push (v 0) (v 1))))], [main1 (le 0 one (le 1 (iff0 (free (v 0)) (free (v 0))) (push new (v 1))))]),
 ("in_one_branch_then_freed", [main1 (le 0 one (le 1 (iff0 (c 0) (free (v 0))) (le 2 (free (v 0)) new)))], [main1 (le 0 one (iff0 (le 1 (free (v 0)) new) (v 0)))]),
 ("lent_to_a_function_that_frees", [fn 1 1 (le 1 (get (v 0) (c 0)) (le 2 (free (v 0)) (v 1))), main1 (le 0 one (le 1 (.call 0 [v 0]) (push (v 0) (v 1)))) 1],
   [fn 1 1 (le 1 (get (v 0) (c 0)) (le 2 (free (v 0)) (v 1))), main1 (le 0 one (le 1 (.call 0 [v 0]) (push new (v 1)))) 1]),
 ("through_two_parameters", [fn 2 1 (le 2 (free (v 0)) (size (v 1))), main1 (le 0 one (le 1 (.call 0 [v 0, v 0]) (push new (v 1)))) 1],
   [fn 2 1 (le 2 (free (v 0)) (size (v 1))), main1 (le 0 one (le 2 one (le 1 (.call 0 [v 0, v 2]) (le 3 (free (v 2)) (push new (v 1)))))) 1]),
 ("other_name", [main1 (le 0 one (le 1 (v 0) (le 2 (free (v 1)) (le 3 (size (v 0)) (push new (v 3))))))], [main1 (le 0 one (le 1 (v 0) (le 3 (size (v 1)) (le 2 (free (v 1)) (push new (v 3))))))]),
 ("name_of_a_lent_one", [fn 1 1 (le 1 (v 0) (le 2 (free (v 1)) (size (v 0)))), main1 (le 0 one (le 1 (.call 0 [v 0]) (push new (v 1)))) 1],
   [fn 1 1 (le 1 (v 0) (le 3 (size (v 1)) (le 2 (free (v 1)) (v 3)))), main1 (le 0 one (le 1 (.call 0 [v 0]) (push new (v 1)))) 1]),
 ("field", [main1 (le 0 (.pair [one, new]) (le 2 (free (v 0)) (le 3 (get (v 0) (c 0)) (push (v 1) (v 3)))) 2)], [main1 (le 0 (.pair [one, new]) (le 2 (free (v 0)) (push (v 1) (v 2))) 2)]),
 ("field_of_a_pair_given_on", [main1 (le 0 (.pair [one, new]) (le 2 (v 0 2) (le 4 (free (v 0)) (push (v 2) (c 1))) 2) 2)], [main1 (le 0 (.pair [one, new]) (le 2 (v 0 2) (le 4 (free (v 3)) (push (v 2) (c 1))) 2) 2)]),
 ("state_of_a_loop", [fn 2 1 (.loop (v 1) (le 2 (free (v 1)) (.cont (v 1)))) 1, main1 (.call 0 [c 3, one]) 1],
   [fn 2 1 (.loop (v 1) (le 2 (free (v 1)) (.cont one))) 1, main1 (.call 0 [c 3, one]) 1]),
 ("lent_state_of_a_loop", [fn 3 1 (.loop (v 2) (le 3 (free (v 1)) (.cont (.pair [v 1, push (v 2) (v 3)])))) 1, main1 (.call 0 [c 3, one, new]) 1],
   [fn 3 1 (.loop (le 4 (free (v 1)) (v 2)) (le 3 (get (v 1) (c 0)) (.cont (.pair [v 1, push (v 2) (v 3)])))) 1, main1 (.call 0 [c 3, one, new]) 1]),
 ("in_the_same_arguments", [main1 (le 0 one (le 1 (get (v 0) (free (v 0))) (push new (v 1))))], [main1 (le 0 one (le 1 (get (v 0) (c 0)) (le 2 (free (v 0)) (push new (v 1)))))]),
 ("in_the_result", [main1 (le 0 one (.prim 9 [v 0, free (v 0)]))], [main1 (le 0 one (.prim 9 [new, free (v 0)]))]),
 ("set_in_one_branch_only", [main1 (le 1 (iff0 (le 0 one (size (v 0))) (c 0)) (le 2 (free (v 0)) (push new (v 1))))], [main1 (le 1 (iff0 (le 0 one (le 3 (size (v 0)) (le 2 (free (v 0)) (v 3)))) (c 0)) (push new (v 1)))]),
 ("never_set", [main1 (le 1 (free (v 0)) (push new (v 1)))], [main1 (le 0 new (le 1 (free (v 0)) (push new (v 1))))]),
 ("set_after", [main1 (le 1 (free (v 0)) (le 0 one (push (v 0) (v 1))))], [main1 (le 0 one (le 1 (free (v 0)) (le 3 one (push (v 3) (v 1)))))]),
 ("a_word_parameter", [fn 1 1 (le 1 (free (v 0)) (c 3)), main1 (push new (.call 0 [c 24])) 1], [fn 1 1 (le 1 (free (v 0)) (c 3)), main1 (push new (.call 0 [one])) 1]),
 ("a_word_parameter_of_two", [fn 2 1 (le 2 (free (v 0)) (v 1)), main1 (le 0 one (push new (.call 0 [.pair [size (v 0), c 3]]))) 1], [fn 2 1 (le 2 (free (v 0)) (v 1)), main1 (le 0 one (le 3 (.call 0 [.pair [one, size (v 0)]]) (le 2 (free (v 0)) (push new (v 3))))) 1]),
 ("a_word_as_the_next_state", [fn 2 1 (.loop (le 2 (free (v 1)) (c 1)) (.cont (c 24))) 1, main1 (push new (.call 0 [c 3, one])) 1],
   [fn 2 1 (.loop (le 2 (free (v 1)) (c 1)) (.cont (v 1))) 1, main1 (push new (.call 0 [c 3, one])) 1]),
 ("a_word", [main1 (le 0 (free (c 24)) new)], [main1 (le 1 new (le 0 (free (v 1)) new))])]
def bytes (l : List UInt64) : ByteArray := ⟨(l.flatMap fun x => (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8).toArray⟩
def main (a : List String) : IO UInt32 := do
  let mut bad := 0
  for (n, w, r) in T do
    for (k, p, want) in [("wrong", w, false), ("right", r, true)] do
      let x := serialize p
      let y := C.o41 x
      if want && !y.isEmpty && y != x then bad := bad + 1; IO.println s!"FINDING {n} {k}: the check changed the program"
      let ok := !y.isEmpty && p.all fun d => C.w33 100000 (serialize [d]) 7 1 8 d.npw.toUInt64 d.id.toUInt64 [] == 1
      if ok != want then bad := bad + 1; IO.println s!"FINDING {n} {k}: accepted = {ok}"
      IO.FS.writeBinFile s!"{a.head!}/{n}.{k}" (bytes x)
  IO.println s!"free_rule: {T.length} wrong programs and {T.length} right ones, {bad} findings"
  return if bad = 0 then 0 else 1
