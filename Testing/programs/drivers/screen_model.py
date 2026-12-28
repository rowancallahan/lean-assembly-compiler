"""The picture of a text, made in another way than nano/screen.lean does: used by fuzz.py and test.py."""
def picture(cols, rows, font, text):   # -> rows * 16 lines of cols * 8 pixels (0 or 1)
    grid, x = [[]], 0
    for b in text:
        if b == 10: grid.append([]); continue
        if len(grid[-1]) == cols: grid.append([])
        grid[-1].append(b)
    grid = grid[-rows:]; grid += [[]] * (rows - len(grid))
    return [bytes(p for b in g + [None] * (cols - len(g)) for p in ([0] * 8 if b is None else map(int, f"{font[b * 16 + y]:08b}"))) for g in grid for y in range(16)]
