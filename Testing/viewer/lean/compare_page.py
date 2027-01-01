#!/usr/bin/env python3
"""compare_page.py C.png LEAN.gray -- largest and mean grey difference."""
import sys
import numpy as np
from PIL import Image
a = np.asarray(Image.open(sys.argv[1]).convert("L"), int)
b = np.frombuffer(open(sys.argv[2], "rb").read(), np.uint8).astype(int).reshape(a.shape)
d = np.abs(a - b)
ink = (a < 255) | (b < 255)
print(f"largest {d.max()}, mean over the page {d.mean():.3f}, mean over inked pixels "
      f"{d[ink].mean():.2f}, pixels differing by more than 8: {(d > 8).sum()} of {d.size}")
