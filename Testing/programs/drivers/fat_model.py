"""FAT32, read in a second way (from Microsoft's "FAT32 File System Specification", version 1.03): used by fuzz.py. And the loop that drivers.c does around nano/fat, for tests under Linux."""
def name83(s):   # one name of a path as a directory has it
    a, _, b = s.upper().partition("."); assert 0 < len(a) <= 8 and len(b) <= 3, s; return (a.ljust(8) + b.ljust(3)).encode()
def model(img, path):   # the bytes of a file, or None: not there or damaged
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); per, first, tab, total = img[13], n(14, 2), n(36, 4), n(32, 4); data = first + img[16] * tab
    if n(510, 2) != 0xAA55 or n(11, 2) != 512 or n(17, 2) or n(22, 2) or per not in (1, 2, 4, 8, 16, 32, 64, 128) or data >= total or not img[16]: return None
    top = min((total - data) // per + 2, tab * 128, 0x0FFFFFF7)
    def chain(c, most):   # clusters from c on, as long as they are numbers of clusters
        while most and 2 <= c < top: yield c; c = n(first * 512 + 4 * c, 4) % 2 ** 28; most -= 1
    where = lambda c: (data + (c - 2) * per) * 512; c = n(44, 4)
    for k, name in enumerate(path):
        e = None
        for d in chain(c, 4096):
            for a in range(where(d), where(d) + per * 512, 32):
                if n(a, 1) == 0: return None      # a sector after the end of the disk is zeros, here and in host
                if n(a, 1) != 0xE5 and not n(a + 11, 1) & 8 and img[a:a + 11] == name: e = a; break
            if e: break
        if e is None or bool(n(e + 11, 1) & 16) != (k < len(path) - 1): return None
        c = n(e + 20, 2) << 16 | n(e + 26, 2)
    size = n(e + 28, 4); need = -(-size // (per * 512))
    if size == 0: return b""
    if need > 65536: return None
    l = list(chain(c, need)); end = n(first * 512 + 4 * l[-1], 4) % 2 ** 28 >= 0x0FFFFFF8 if l else False; return b"".join(img[where(c):where(c) + per * 512].ljust(per * 512, b"\0") for c in l)[:size] if len(l) == need and end else None
def scatter(img, first, R):      # the file or directory that begins at cluster `first`: the same clusters in another order (mtools always writes them in a row); -> its new first cluster
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); per, tab = img[13], n(14, 2) * 512; data = tab + img[16] * n(36, 4) * 512; at = lambda c: data + (c - 2) * per * 512; l = [first]
    while (c := n(tab + 4 * l[-1], 4) % 2 ** 28) < 0x0FFFFFF8: l.append(c)
    b = [bytes(img[at(c):at(c) + per * 512]) for c in l]; R.shuffle(l)
    for i, c in enumerate(l):
        img[at(c):at(c) + per * 512] = b[i]
        for t in range(img[16]): e = tab + t * n(36, 4) * 512 + 4 * c; img[e:e + 4] = (l[i + 1] if i + 1 < len(l) else 0x0FFFFFFF).to_bytes(4, "little")
    return l[0]
def entries(img):      # the root directory while it lies in one cluster: place, name, attributes, first cluster
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); root = (n(14, 2) + img[16] * n(36, 4) + (n(44, 4) - 2) * img[13]) * 512
    for a in range(root, root + img[13] * 512, 32):
        if img[a] == 0: return
        if img[a] != 0xE5 and not img[a + 11] & 8: yield a, bytes(img[a:a + 11]), img[a + 11], n(a + 20, 2) << 16 | n(a + 26, 2)
def scatter_all(img, R, names=None):
    found = list(entries(img)); assert names is None or len([e for e in found if e[1] in names]) == len(names)
    for a, name, kind, c in found:
        if c and not kind & 16 and (names is None or name in names): c = scatter(img, c, R); img[a + 20:a + 22] = (c >> 16).to_bytes(2, "little"); img[a + 26:a + 28] = (c & 0xffff).to_bytes(2, "little")
def wild(img, c):      # the file of two or more clusters that begins at `c` goes on, and ends, in the first cluster behind the disk's last one; -> whether the table has room for that
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); per, tab = img[13], n(14, 2) * 512; top = (n(32, 4) - n(14, 2) - img[16] * n(36, 4)) // per + 2
    while n(tab + 4 * n(tab + 4 * c, 4), 4) < 0x0FFFFFF8: c = n(tab + 4 * c, 4)
    if top >= n(36, 4) * 128: return False
    img[tab + 4 * c:tab + 4 * c + 4] = top.to_bytes(4, "little"); img[tab + 4 * top:tab + 4 * top + 4] = b"\xff\xff\xff\x0f"; return True
def damage(img):      # loop.txt runs in a circle, wild.txt ends behind the last cluster, the directory ring has no end and runs in a circle
    n = lambda a, k: int.from_bytes(img[a:a + k], "little"); per, tab, total = img[13], n(14, 2) * 512, n(32, 4); data = tab // 512 + img[16] * n(36, 4); f = {name: c for _, name, _, c in entries(img)}
    def then(c, to): img[tab + 4 * c:tab + 4 * c + 4] = to.to_bytes(4, "little")
    then(n(tab + 4 * f[b"LOOP    TXT"], 4), f[b"LOOP    TXT"]); assert wild(img, f[b"WILD    TXT"]); c = f[b"RING       "]; then(c, c); a = (data + (c - 2) * per) * 512
    for i in range(0, per * 512, 32):
        if img[a + i] == 0: img[a + i:a + i + 32] = b"\xe5" * 32
def host(run, img, path):   # -> the bytes or None, and how many sectors were read to find them
    q = bytes([len(path)]) + b"".join(path); seen = set(); big = lambda b: int.from_bytes(b, "big")
    while True:
        r = run(q)
        if r[0] == 1:
            s = big(r[1:]); assert len(r) == 5 and s not in seen and (s == 0 or s < int.from_bytes(img[32:36], "little")), f"wants sector {s}, read before: {s in seen}"
            seen.add(s); q += r[1:] + img[s * 512:s * 512 + 512].ljust(512, b"\0"); continue
        if r[0] == 0: assert r == b"\0"; return None, len(seen)
        assert r[0] == 2; per, size, l = r[1], big(r[2:6]), [big(r[i:i + 4]) for i in range(6, len(r), 4)]
        return b"".join(img[s * 512:(s + per) * 512].ljust(per * 512, b"\0") for s in l)[:size], len(seen)
