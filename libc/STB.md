<!-- SPDX-License-Identifier: GPL-2.0-only -->
# `stb_image` for a picture viewer: a trial. Nothing in the repository but this page.
`stb_image.h` v2.34 of github.com/nothings/stb at `21866938dc8288aec83f31bb02e655a0d3847cd7`, unchanged; taken under **MIT** (the file offers MIT or public domain). Only PNG and JPEG (`STBI_ONLY_PNG`, `STBI_ONLY_JPEG`), a main of 10 lines.

- Builds unchanged with `leanbox-cc`: **96 KB** for the box. The runs were on Linux with our library (165 KB there, with the network in it); not run in the box.
- A 1920 x 1080 picture: **14.5 MB** peak for PNG, 11.5 MB for JPEG (the whole process, native). The box has it.
- 38 good pictures against Pillow (13.0.0; libpng, libjpeg), made by the trial: PNG in RGB, RGBA, grey, grey with alpha, palette, 1 bit, 16 bit: **the same bytes**. JPEG grey, CMYK and 1920 x 1080: within 3 of 255. **JPEG with subsampled colour and an odd width or height: up to 236 of 255 in the last columns or rows**; seen in 3 such pictures looked at, no pixel more than 8 off elsewhere. The two readers fill the edge differently; which is right was not looked up.
- 14 broken files (cut, bytes changed, header and noise): stb refused all, as Pillow did; none crashed. 14 files are no test of its safety: its own head warns against untrusted input. In the box a hostile picture gets the rights of the viewer.
