#!/usr/bin/env python3
"""renumber_selfin.py OLDREV: the definition numbers in Nano/Tests/SelfInPath.lean follow the compiler's source.
Old number -> name (source at OLDREV, the last commit at which the file built) -> new number (source now)."""
import re, subprocess, sys
SRC, PATH = 'Testing/nano/v2self/self_S_input.txt', 'Nano/Tests/SelfInPath.lean'
def names(text):
    out = re.findall(r'^def (\S+)', text, re.M)
    assert len(out) == len(set(out)) and len(out) > 700
    return out
old = names(subprocess.run(['git', 'show', f'{sys.argv[1]}:{SRC}'], capture_output=True, text=True, check=True).stdout)
new = names(open(SRC).read())
count = open('Nano/SelfHost/Cert/PC.lean').read().count(': DefA :=')
assert count == len(new), (count, len(new))
place = {name: i for i, name in enumerate(new)}
def moved(number):
    if int(number) == len(old): return str(len(new))  # all definitions
    name = old[int(number)]
    assert name in place, f'{name} (number {number}) is gone'
    return str(place[name])
text = open(PATH).read()
one = re.compile(r'(PC\.[bdzs]|\bok_|\bgood |\bquiet \[\] |\bF \[\] |\bPre \[\] |\bpre_length \[\] |ms\[)(\d+)')
two = re.compile(r'\bcal (\d+) (\d+)')
text, k1 = one.subn(lambda m: m[1] + moved(m[2]), text)
text, k2 = two.subn(lambda m: f'cal {moved(m[1])} {moved(m[2])}', text)
assert k1 > 300 and k2 > 30, (k1, k2)
open(PATH, 'w').write(text)
print(k1, 'and', k2, 'places')
