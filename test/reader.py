# SPDX-License-Identifier: GPL-2.0-only
"""A careful reader, who knows the README but not the files: takes the cells of a picture, and says which lines were typed, and which bytes a tool gave. Written without the specification. For fuzz.py and listing.py. UNPROVEN test glue."""
def reads(b, cols):
    z = 2 * cols + 4; out = []; go = False
    for i in range(0, len(b), z):
        r = b[i:i + z]; bar = r[1]; c = [(r[j], r[j + 1]) for j in range(2, z - 2, 2)]
        if bar == 0: assert not any(r) and not out; continue      # nothing yet, above the first line
        while c and c[-1] == (0, 0): c.pop()
        assert all(q[1] in (1, 2) for q in c) and r[-2:] in (b"\0\0", b"+\2")
        if go: assert out[-1][0] == bar; out[-1][1].extend(c)
        else: out.append((bar, c))
        go = r[-2:] == b"+\2"
    assert not go; return [(bar, *word(c)) for bar, c in out]
def word(c):      # cells -> the bytes, and what is left at the end: a dim % or _
    out = b""; i = 0; s = "".join(chr(q[0]) if q[1] == 2 else "\0" for q in c)
    while i < len(c):
        if c[i][1] == 1: assert 32 <= c[i][0] < 127; out += bytes([c[i][0]]); i += 1
        elif s[i] in "->": j = s.index(">", i); assert j % 8 == 7 and j - i < 8 and set(s[i:j]) <= {"-"}; out += b"\t"; i = j + 1
        elif s[i] == ".": out += b" "; i += 1
        elif s[i:i + 2] == "\\r": out += b"\r"; i += 2
        elif s[i:i + 2] == "\\x": out += bytes([int(s[i + 2:i + 4], 16)]); i += 4
        else: assert i == len(c) - 1 and s[i] in "%_", s; return out, s[i]
    return out, ""
