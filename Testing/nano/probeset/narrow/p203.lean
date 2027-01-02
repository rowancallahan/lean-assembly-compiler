def g (a b c d e f h i j : UInt64) : UInt64 := a+b+c+d+e+f+h+i+j
def w (v : UInt64) : List UInt8 := put (put (put (put (put (put (put (put [] v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)
def m (x : List UInt8) : List UInt8 := w (g 1 2 3 4 5 6 7 8 9)
