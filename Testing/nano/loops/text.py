"""text.py: Lean text without comments and strings, and its blocks by indentation (for count.py, places.py)"""
import re
def clean(s):
    o, i, d = [], 0, 0
    while i < len(s):
        if s.startswith("/-", i): d += 1; i += 2; continue
        if d and s.startswith("-/", i): d -= 1; i += 2; continue
        if d: o.append("\n" if s[i] == "\n" else ""); i += 1; continue
        if s.startswith("--", i): i = s.find("\n", i) if "\n" in s[i:] else len(s); continue
        if s[i] == '"':
            j = i + 1
            while s[j] != '"': j += 2 if s[j] == "\\" else 1
            o.append('""' + "\n" * s.count("\n", i, j)); i = j + 1; continue
        o.append(s[i]); i += 1
    return "".join(o)
ind = lambda l: len(l) - len(l.lstrip())
def block(L, i):
    """the lines under line i"""
    j = i + 1
    while j < len(L) and (not L[j].strip() or ind(L[j]) > ind(L[i])): j += 1
    return [l for l in L[i + 1:j] if l.strip()]
