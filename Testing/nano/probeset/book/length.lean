def length {α : Type} : List α → Nat
  | [] => 0
  | y :: ys => Nat.succ (length ys)
