
/-! ## The claim (Testing/notes/STREAMING.md), stated, NOT proved. `Old.spec` is the specification of the whole tool, `m` the nano program of the step.
`steps.py` puts this file behind the tool, its specification and the step, and tries the claim on random inputs and cuts. -/
structure InPieces (S : Type) where
  start : S
  step (s : S) (piece : List UInt8) : S × List UInt8
  fin (s : S) : List UInt8
def InPieces.from' {S : Type} (M : InPieces S) (s : S) : List (List UInt8) → List UInt8
  | [] => M.fin s
  | p :: ps => (M.step s p).2 ++ M.from' (M.step s p).1 ps
/-- the input block of a step -/
def stepIn (args : List (List UInt8)) (ended : Bool) (state piece : List UInt8) : List UInt8 := Old.block args [] ((if ended then 1 else 0) :: (Old.size4 state.length ++ state ++ piece))
/-- what a step gives back: status, state, output. The last five bytes are the length of the state and the status -/
def stepOut (o : List UInt8) : UInt8 × List UInt8 × List UInt8 :=
  let z := (o.drop (o.length - 5)).take 4 |>.foldl (fun a b => a * 256 + b.toNat) 0
  let t := o.take (o.length - 5)
  (o.getLastD 0, t.drop (t.length - z), t.take (t.length - z))
/-- The nano program as a machine: the state is its status and its own state. When a status is not 0, nothing more happens. The last byte is the exit status -/
def machine (args : List (List UInt8)) : InPieces (UInt8 × List UInt8) where
  start := (0, [])
  step s p := if s.1 ≠ 0 then (s, []) else let r := stepOut (m (stepIn args false s.2 p)); ((r.1, r.2.1), r.2.2)
  fin s := if s.1 ≠ 0 then [s.1] else let r := stepOut (m (stepIn args true s.2 [])); r.2.2 ++ [r.1]
/-- **For all arguments and every way to cut the input into pieces, at least one of them, the outputs together are what the whole tool gives.** The caller begins with an empty piece. -/
def Claim : Prop := ∀ (args pieces : List (List UInt8)), args.length < 256 → (∀ a ∈ args, 0 ∉ a) → args.flatten.length < 2 ^ 19 → (∀ p ∈ pieces, p.length ≤ 2 ^ 16) → pieces.flatten.length < 2 ^ 32 →
  (machine args).from' (machine args).start ([] :: pieces) = (Old.spec args [] pieces.flatten).2 ++ [(Old.spec args [] pieces.flatten).1]
/-- the claim for one case -/
def good (args pieces : List (List UInt8)) : Bool :=
  (machine args).from' (machine args).start ([] :: pieces) == (Old.spec args [] pieces.flatten).2 ++ [(Old.spec args [] pieces.flatten).1]
