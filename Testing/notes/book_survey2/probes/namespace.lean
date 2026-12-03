namespace Foo
def z (a : UInt64) : UInt64 := a
end Foo
def m (x : List UInt8) : List UInt8 := put [] (z (rd x 0))
