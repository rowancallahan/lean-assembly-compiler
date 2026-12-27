-- an output list is extended twice: refused by the ownership stage o41 only (stage/stages.txt); own_list_ok is the same without the second use
def m (x : List UInt8) : List UInt8 := let o := put [] 1; let p := put o 2; put o 3
