import sys, tempfile, re, collections
from multiprocessing import Pool
import gen
from nano import *
def f(sd):
    src = gen.program(sd)
    with tempfile.TemporaryDirectory() as t: return src, bool(compile_rv(src, t))
FE = {"let-pair":r"let \(a\d+, b\d+\)", "nested":r"let \(a\d+, q", "<<<":"<<<", ">>>":">>>", "bget":"bget", "bsize":"bsize","bset":"bset","bpush":"bpush","call":r"\(h\d", "pair-if":r"then \(", "len x":"len x", "let":r"\(let v", "if-in-if":r"if \(?if", "rd-nest":r"rd x \(rd", "retU":r"→ UInt64\n", "list-if": r"\(if [^\n]* then \[\]", "bigfuel":"100000", "natcmp":r"if \d+ [<=]+ \d+ then", "hdef-pair":"× ", "Buf":"Buf", "put-let":r"let o\d", "<":" < ","==":" == "}
if __name__ == "__main__":
    with Pool(8) as p: rs = p.map(f, range(int(sys.argv[1]), int(sys.argv[2])))
    print("acc", sum(a for _, a in rs), "of", len(rs))
    for k, pat in FE.items():
        m = [a for s, a in rs if re.search(pat, s)]
        print(f"{k:10} n={len(m):4} acc={sum(m):4}")
