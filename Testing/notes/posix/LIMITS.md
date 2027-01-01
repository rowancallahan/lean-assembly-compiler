## One list, not two
A list that the program builds is `Bytes` and cannot go where a function takes the input `List UInt8`.
`def f (y : List UInt8) : UInt64 := rd y 0` with `def m (x : List UInt8) : List UInt8 := put [] (f (put [] 32))` is refused.
A wish for the compiler: let a built list go where a function reads a list (7 cases of sed in the toybox/busybox suites).
Blocks `sed -e 'a\' -e text` (also `i\`, `c\`, `{` across `-e`): the scripts behind `-e` must be read as one text (XCU sed, OPTIONS), and that
text would be built. Without it every function that reads a script, `lib/Read` included, would have to be written twice.
