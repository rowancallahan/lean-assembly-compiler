inductive Tr where | leaf | node (l r : Tr)
def sz : Tr → UInt64 | .leaf => 1 | .node l r => sz l + sz r
def m (s : List UInt8) : List UInt8 := put [] (sz (if rd s 0 < 3 then .leaf else .node .leaf .leaf))
