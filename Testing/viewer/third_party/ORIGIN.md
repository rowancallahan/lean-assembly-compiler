# Third-party code taken over unchanged

## stb_image.h, stb_truetype.h

Source: https://github.com/nothings/stb
Commit pinned: 21866938dc8288aec83f31bb02e655a0d3847cd7
License: public domain (Unlicense) OR MIT, dual-licensed — see stb_LICENSE.
Used unchanged, except where noted at the top of a local wrapper file.

stb_image.h: PNG and JPEG decoding, and its zlib/inflate routine (also used
for PDF Flate streams, since it's the same DEFLATE format).
stb_truetype.h: TrueType/OpenType glyph outlines, for embedded TrueType fonts.
It does NOT read Type 1 fonts (the kind plain TeX/LaTeX embed by default),
so Type 1 glyph extraction is our own small reader, not from stb.

stb_image_write.h: PNG encoding, for writing the rendered page out to look at.
Same commit, same license, taken unchanged.
