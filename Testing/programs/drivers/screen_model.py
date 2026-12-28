"""The picture of a text, made in another way than nano/screen.lean does: used by fuzz.py and test.py."""
import functools
def pgm(path):   # a font of fonts/: -> cell width, cell height, 256 letters
    magic, wh, top, b = open(path, "rb").read().split(b"\n", 3); w, h = map(int, wh.split()); assert (magic, top, w % 95, len(b)) == (b"P5", b"255", 0, w * h); cw = w // 95
    g = {32 + i: b"".join(b[y * w + i * cw:y * w + i * cw + cw] for y in range(h)) for i in range(95)}; return cw, h, b"".join(g.get(i, bytes(cw * h)) for i in range(256))
def grid(cols, rows, text):   # the last rows of the wrapped text; text: pairs of letter and colour
    g = [[]]
    for b, k in text:
        if b == 10: g.append([]); continue
        if len(g[-1]) == cols: g.append([])
        g[-1].append((b, k))
    g = g[-rows:]; return g + [[]] * (rows - len(g))
def picture(cols, rows, cell, colours, text):   # -> rows * ch lines of cols * cw pixels, 4 bytes each; colours: 17, the last one is behind the letters
    cw, ch, font = cell; back = colours[16]; none = bytes([*back, 0]) * cw
    @functools.cache
    def part(b, k, y): return b"".join(bytes([*((p * (255 - a) + q * a) // 255 for p, q in zip(back, colours[k % 16])), 0]) for a in font[(b * ch + y) * cw:(b * ch + y) * cw + cw])
    return [b"".join([part(b, k, y) for b, k in g] + [none] * (cols - len(g))) for g in grid(cols, rows, text) for y in range(ch)]
def ask(cols, rows, cell, colours, text, first, n): return bytes([cols, rows, cell[0], cell[1]]) + first.to_bytes(2, "big") + n.to_bytes(2, "big") + b"".join(map(bytes, colours)) + cell[2] + bytes(x for p in text for x in p)
