import sys, tempfile
from nano import *
H = "def m (x : List UInt8) : List UInt8 := "
for body in sys.argv[1:]:
    with tempfile.TemporaryDirectory() as t:
        src = body if body.startswith("def") else H + body
        c = compile_rv(src + "\n", t)
        print("REJ" if not c else "ACC " + run_rv(c, bytes([5,3,7]), t)[1].hex(), "|", body[:90])
