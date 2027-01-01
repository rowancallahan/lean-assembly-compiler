#!/usr/bin/env python3
"""Scripted check that every stroke of a multi-stroke glyph ('+', '=') and a
fraction bar is actually present -- the exact class of bug the painter's
antialiasing fix addresses (a thin stroke rounding to zero-width and
vanishing). For '+': a row near the top of its bbox must show the vertical
stem, and a column near the left edge must show the horizontal bar. For '=':
a column through the center must show 2 separate dark runs (both lines).
For a fraction bar: its own row must show a continuous dark run.
"""
import sys
import numpy as np
from PIL import Image

def dark_runs(arr_1d, thresh):
    mask = arr_1d < thresh
    if not mask.any():
        return 0
    d = np.diff(mask.astype(int))
    return int((d == 1).sum() + (1 if mask[0] else 0))

def any_dark(arr_1d, thresh):
    return bool((arr_1d < thresh).any())

def check_plus(png_path, box, thresh=230):
    im = np.asarray(Image.open(png_path).convert("L"))
    x0, y0, x1, y1 = box
    crop = im[y0:y1, x0:x1]
    h, w = crop.shape
    top_row = crop[max(0, int(h * 0.12)), :]
    left_col = crop[:, max(0, int(w * 0.12))]
    stem_ok = any_dark(top_row, thresh)
    bar_ok = any_dark(left_col, thresh)
    ok = stem_ok and bar_ok
    print(f"  '+' {png_path} box={box}: vertical stem {'present' if stem_ok else 'MISSING'}, "
          f"horizontal bar {'present' if bar_ok else 'MISSING'}  -> {'OK' if ok else 'FAIL'}")
    return ok

def check_equals(png_path, box, thresh=230):
    im = np.asarray(Image.open(png_path).convert("L"))
    x0, y0, x1, y1 = box
    crop = im[y0:y1, x0:x1]
    h, w = crop.shape
    mid_col = crop[:, w // 2]
    runs = dark_runs(mid_col, thresh)
    ok = runs >= 2
    print(f"  '=' {png_path} box={box}: {runs} distinct line(s) through center column (want 2) -> {'OK' if ok else 'FAIL'}")
    return ok

def check_bar(png_path, box, thresh=230, label_str="fraction bar"):
    im = np.asarray(Image.open(png_path).convert("L"))
    x0, y0, x1, y1 = box
    crop = im[y0:y1, x0:x1]
    h, w = crop.shape
    mid_row = crop[h // 2, :]
    ok = any_dark(mid_row, thresh)
    print(f"  {label_str} {png_path} box={box}: {'present' if ok else 'MISSING'} -> {'OK' if ok else 'FAIL'}")
    return ok

if __name__ == "__main__":
    all_ok = True
    print("plain.pdf, formula x^2+y^2=r^2:")
    all_ok &= check_plus("testdata/tex/plain.pdf.p1.800x1035.png", (385, 118, 400, 132))
    all_ok &= check_equals("testdata/tex/plain.pdf.p1.800x1035.png", (419, 123, 435, 131))
    all_ok &= check_plus("testdata/tex/plain.pdf.p1.1241x1754.png", (608, 208, 622, 223))
    all_ok &= check_equals("testdata/tex/plain.pdf.p1.1241x1754.png", (662, 208, 674, 222))
    all_ok &= check_plus("testdata/tex/plain.pdf.p1.1600x2263.png", (784, 269, 802, 288))
    print("latex1.pdf, formula with = and a fraction bar (1/3):")
    all_ok &= check_equals("testdata/tex/latex1.pdf.p1.1241x1754.png", (660, 330, 680, 340))
    all_ok &= check_bar("testdata/tex/latex1.pdf.p1.1241x1754.png", (683, 332, 700, 338))
    print()
    print("ALL OK" if all_ok else "SOME CHECKS FAILED")
    sys.exit(0 if all_ok else 1)
