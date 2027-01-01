#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""fonts.py: draws the letters 32 to 126 of three fonts (the packages fonts-jetbrains-mono, fonts-ibm-plex, fonts-hack-ttf; needs Pillow) into fonts/NAME-SIZE.pgm: a byte of coverage per pixel, all letters side by side.
The pictures are committed, so a build needs neither this script nor the fonts. Their licences: fonts/LICENSE-NAME.txt. `slab` is made from IBM Plex Mono; its licence reserves that font's name, so ours is another."""
import os
from PIL import Image, ImageDraw, ImageFont
H = os.path.dirname(os.path.abspath(__file__)) + "/fonts/"; T = "/usr/share/fonts/truetype/"
FONTS = {"jetbrains": "jetbrains-mono/JetBrainsMono-Regular.ttf", "slab": "ibm-plex/IBMPlexMono-Regular.ttf", "hack": "hack/Hack-Regular.ttf"}
SIZES = {"normal": (10, 22), "large": (14, 32), "huge": (20, 44)}
def draw(font, px, cw, ch):      # None: a letter does not fit into its cell
    f = ImageFont.truetype(T + font, px, layout_engine=ImageFont.Layout.BASIC); up, down = f.getmetrics(); im = Image.new("L", (95 * cw, ch))
    if round(f.getlength("m")) > cw: return None
    for i in range(95):
        pad = 2 * ch; big = Image.new("L", (cw + 2 * pad, ch + 2 * pad)); ImageDraw.Draw(big).text((pad + (cw - f.getlength(chr(32 + i))) / 2, pad + (ch - up - down) // 2), chr(32 + i), 255, f)
        b = big.getbbox()
        if b and (b[0] < pad or b[1] < pad or b[2] > pad + cw or b[3] > pad + ch): return None
        im.paste(big.crop((pad, pad, pad + cw, pad + ch)), (i * cw, 0))
    return im
if __name__ == "__main__":
    for name, file in FONTS.items():
        for size, (cw, ch) in SIZES.items():
            px = max(p for p in range(8, 60) if draw(file, p, cw, ch)); im = draw(file, px, cw, ch); im.save(H + f"{name}-{size}.pgm"); print(name, size, px)
