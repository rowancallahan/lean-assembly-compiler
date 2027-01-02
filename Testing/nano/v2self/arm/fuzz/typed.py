"""typed.py: expression texts that the number rule accepts (Testing/notes/NUM_RULE.md), for gen.py and fuzz_arith.py.  `(k E)` is E as an argument, so its
numbers are UInt64: used where a plain number stands left of a shift, or where an operator, a comparison or a shift has plain numbers only."""
import re
K = 'def k (a : UInt64) : UInt64 := a\n'
def number(e): return re.search(r'(?<![\w.])\d', e)
def known(e): return re.search(r'\b(?!if\b|then\b|else\b)[a-z]\w*', e)      # an operand of known type somewhere
def event(e): return re.search(r'<<<|>>>|\blet\b', e)
def arg(e): return f'(k ({e}))'
def pair(a, op, b): return f"{arg(a) if number(a) and event(b) or not known(a + ' ' + b) else a} {op} {b}"
def shift(a, op, n): return f'{a if known(a) else arg(a)} {op} {n}'
def branches(t, f): return f'then {arg(t) if number(t) and event(f) or not known(t + " " + f) else t} else {f}'
