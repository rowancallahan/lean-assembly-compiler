#!/usr/bin/env python3
"""draw.py FONT.ttf: draws the letters 32 to 126 into cells of one size, a byte of coverage per pixel: small.pgm, medium.pgm, large.pgm, all letters side by side in one grey picture.
The pictures are committed, so the build needs neither this script nor the font (JetBrainsMono-Regular.ttf 2.304, SIL Open Font License 1.1, OFL.txt). Needs Pillow."""
import os, sys
from PIL import Image, ImageDraw, ImageFont
for name, px, (cw, ch) in ("small", 14, (8, 18)), ("medium", 18, (11, 24)), ("large", 28, (17, 37)):
    f = ImageFont.truetype(sys.argv[1], px, layout_engine=ImageFont.Layout.BASIC); up, down = f.getmetrics(); im = Image.new("L", (95 * cw, ch))
    for i in range(95):
        c = Image.new("L", (cw, ch)); ImageDraw.Draw(c).text(((cw - f.getlength(chr(32 + i))) / 2, (ch - up - down) // 2), chr(32 + i), 255, f); im.paste(c, (i * cw, 0))
    im.save(os.path.join(os.path.dirname(os.path.abspath(__file__)), name + ".pgm")); print(name, px, cw, ch, f.getlength("m"), up, down)
