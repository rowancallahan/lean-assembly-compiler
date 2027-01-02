"""Reference scores for ed/nw/sw (plain Python ints). usage: ref.py KIND HEXINPUT -> 8-byte LE hex of the result."""
import sys
def split(x):
    la = x[0]; assert len(x) >= la + 1; return x[1:1+la], x[1+la:]
def ed(a, b):
    p = list(range(len(b)+1))
    for i in range(1, len(a)+1):
        q = [i]
        for j in range(1, len(b)+1): q.append(min(p[j]+1, q[j-1]+1, p[j-1]+(a[i-1] != b[j-1])))
        p = q
    return p[-1]
def nw(a, b, M=2, X=-1, G=-2):
    p = [G*j for j in range(len(b)+1)]
    for i in range(1, len(a)+1):
        q = [G*i]
        for j in range(1, len(b)+1): q.append(max(p[j]+G, q[j-1]+G, p[j-1]+(M if a[i-1]==b[j-1] else X)))
        p = q
    return p[-1]
def sw(a, b, M=2, X=-1, G=-2):
    p = [0]*(len(b)+1); t = 0
    for i in range(1, len(a)+1):
        q = [0]
        for j in range(1, len(b)+1):
            q.append(max(0, p[j]+G, q[j-1]+G, p[j-1]+(M if a[i-1]==b[j-1] else X))); t = max(t, q[-1])
        p = q
    return t
if __name__ == '__main__':
    x = bytes.fromhex(sys.argv[2]); a, b = split(x)
    v = {'ed': ed, 'nw': nw, 'sw': sw}[sys.argv[1].split('_')[0]](a, b)
    print((v % 2**64).to_bytes(8, 'little').hex(' '))
