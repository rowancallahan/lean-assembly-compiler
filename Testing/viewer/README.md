# Testing/viewer: a picture, PDF and DVI viewer for LeanBox

Plain C, no threads, no GPU. `view FILE PAGE WIDTH HEIGHT` reads a PDF, DVI, PNG or
JPEG and writes raw pixels and a PNG beside the file. `make` builds it,
`make asan` the checked build.

    readers -> one list of drawing orders (src/drawlist.h) -> one painter

| file | what |
|---|---|
| `src/raster.c` | outlines to coverage: exact area per pixel for straight edges, curves cut to within 0.04 px |
| `src/ttf.c`, `src/type1.c`, `src/cff.c`, `src/font.c` | TrueType, Type 1 and CFF outlines, every read checked |
| `src/painter.c` | letter cache (4 positions per pixel across, whole baselines), x-heights and thin rules on whole rows, pictures area-averaged, a damage rectangle |
| `src/pdf_reader.c` | the PDF subset |
| `src/dvi_reader.c` | TeX's DVI: letters and rules, `.tfm` widths, `.pfb` outlines |
| `src/scroll.c`, `scroll.h` | scrolling: a ring of rows two screens high, copied to the screen |
| `src/text.c`, `text.h` | text for windows and the terminal: needs only `raster.c`, `ttf.c`, libm; no system calls, no allocation |
| `lean/` | the painter defined and proved in Lean; `lean/PAINT.md` |
| `src/main.c`, `src/io.c` | the only files that call the system |

Environment: `VIEW_PAINTER=lean/paintpage` paints with the Lean painter (grey only,
no pictures or clips; build it with `lean/build.sh`), `VIEW_TIME=1` prints times, `VIEW_HINT=0` switches the row fitting
off (rows: x-height up from .4 px, cap height to the nearest), `VIEW_GAMMA=g` blends in v^g (default 1: the stored values; 1.4 and 1.8
made small dark text thin).

PDF: xref tables and streams, object streams, Flate, ASCII85, ASCIIHex, JPEG,
pages, text with embedded Type 1, TrueType and CFF fonts (simple, and Type0 with
Identity encoding), fills, strokes, images, forms.

Not drawn, and named in the "not drawn:" line: Type 3 fonts, fonts
that are not embedded (a box per letter), transparency,
shadings, patterns, inline images, dashes, outline text. Clipping paths that
are not rectangles are cut to their box (named). Strokes have no round or
pointed joins (not named).

## DVI

Fonts are looked for in the folders of `VIEW_FONTS` (colon-separated), else in
TeX Live's Computer Modern and AMS folders: `<name>.tfm` and `<name>.pfb`.
The page is US Letter with TeX's origin 1 inch in, or what a `papersize=`
special says. Other specials (colour, graphics) are named, not done; virtual
fonts and PK bitmap fonts are not read. Against pdfTeX's PDF of the same text
(150 dpi) the pages differ only by single-pixel rounding of positions: mean 3
grey steps on inked pixels. `testdata/dvi/`: a two-page plain TeX file.

## SVG

`view` calls lean-svg as a second program: `VIEW_SVG=path/to/lean-svg ./view x.svg 1 W H`.
It shows lean-svg's PNG centred on white and puts its warnings in the "not drawn:"
line. Without `VIEW_SVG` an SVG gives `svg-needs-VIEW_SVG`. The box build has no SVG
(no second program there).

Tried with lean-svg `df8e663` (Apache-2.0, the owner's repository; nothing of it is
copied here), built with Lean 4.34.0: a 47 MB program, so it does not fit in the box.
It gives a picture, not shapes, so `lean/` is not used for SVG. The ten files in
`testdata/svg/` (written for this) against `rsvg-convert`, 400 x 300, difference of
the worst channel per pixel:

| files | mean of 255 | what differs |
|---|---|---|
| shapes, paths, strokes, gradients, transforms, opacity and clip, pattern and marker, filter and blend | 0.06 to 0.42 | edge pixels, blur edges |
| text | 6.7 | no serif default font here (Noto Sans used, named); another serif italic; lean-svg draws the text on a path, rsvg does not |
| chart with CSS | 3.6 | lean-svg ignores `:nth-of-type(odd)`, so all bars have one colour, **without a warning**; text a fraction of a pixel apart |

Per file 24 to 68 ms including starting lean-svg.

Smallest case of the CSS difference: `testdata/svg/nth_of_type.svg`, with
`nth_of_type.lean-svg.png` (both squares blue, no warning) and `nth_of_type.rsvg.png`
(left red, as CSS says).

## LeanBox

`box/build.sh OUT` makes one raw file (needs `MUSL` = a built musl tree and `LEANBOX` =
a checkout of `keep_round1_musl`; that code is GPL-2.0, so the result is too; none of it
is copied here). The 12 Computer Modern fonts are inside (`box/OFL.txt`). The box program
is `view FILE PAGE WIDTH HEIGHT [OUT.ppm]` and prints a checksum of the pixels.
`box/build.sh x.linux` makes the same sources static with musl-gcc, for measuring.

| measured (Letter, 1275 x 1650) | value | limit |
|---|---|---|
| raw file | 686,224 bytes | 1 MiB |
| memory in use at most (musl-gcc build, mmap and brk) | 11.6 MiB, largest piece 6.0 | 55 and 43 MiB |
| stack | runs with 1 MiB | 1 MiB |

Same pixels as the normal build on one DVI and four PDF pages. System calls (strace of
the musl-gcc build): open, readv, lseek, close, writev, mmap, munmap, brk, ioctl,
arch_prctl, set_tid_address, exit_group; each has a case in `libc/table.c`. Smaller
there: letter cache 4 MiB, one unpacked PDF stream at most 16 MiB (a larger one stops
the program). Not done: never run in LeanBox or QEMU, no pixels on a screen, no way
yet for the input file to get into the box.

## Times

`make check` (median of 15, one core of a cloud VM), Letter page at 150 dpi,
2500 to 4200 letters: first 7 to 26 ms (read and paint), again 2 to 4 ms.
Terminal 80 x 25: about 1.5 ms the first time, under 1 ms again.

## Scrolling (`scroll.h`)

`painter_render_at` paints a window of the page at any zoom. `Scroll` keeps one
picture as wide as the screen and two screens high: page row y is in ring row
y mod (2 x height), so half a screen stays ready above and below. `show_part` only
copies rows; `scroll_to` paints the rows that are missing; `scroll_ahead` paints one
band of 64 rows outside the view when there is time. A new page, zoom or column
(`scroll_set`) paints the visible part first. Pages are not kept or painted ahead,
and panning sideways repaints.

Memory for a 1280 x 800 screen, whatever the page and zoom: 8,437,760 bytes (ring at
4 bytes a pixel, 8,192,000, and one band to paint in). A grey page uses one byte a
pixel, 2,048,000 of the ring; `show_part` copies in the ring's format, so a 32-bit
screen needs grey expanded.

`make check` compares what is copied with direct painting and with the whole zoomed
page, at 200 offsets and over 400 random steps, jumps and zooms, and prints the
slowest single steps. Worst over six test pages and two runs: copy of ready rows
1.0 ms, one band ahead 0.9 ms, a 40-row step that has to paint 1.6 ms, jump 11 ms,
new zoom (no letters cached) 57 ms. No program here reads keys yet, so `view` does
not use it. No Lean proof for the ring.

Paths are now rasterized in strips of 64 page rows, so that a pixel does not depend
on which rows are painted (before, it could differ by one grey step; on the test pages
the pictures are unchanged).

## Text (`text.h`)

`text_font` (set up a size in the caller's memory), `text_measure`,
`text_draw` (fill a rectangle and draw one line into it), and the metrics.
A fixed-pitch font gets whole-pixel cells. Light text on dark has its middle
coverage raised (v^0.8). No kerning, ligatures, combining marks or
right-to-left. Pictures: `pictures/term_*.png` (three schemes, 13/15/20 px,
JetBrains Mono).

## Tests

- `make check`: painting again, and repainting 200 random rectangles, gives the
  same bytes as the full painting; a text draw stays inside its rectangle.

- `testdata/pages/`: six Letter pages made here (pdfLaTeX, XeLaTeX, LibreOffice,
  reportlab), `make.sh` remakes them, `FONTS.md` has the font licences.
- `pictures/`: three of them at 150 dpi as this viewer draws them.
- `compare.py OURS REF`: against `pdftoppm` renders.
- `corpus.py ./view DIR CORPUS.md`: the TeX Live files; results in `CORPUS.md`.
- `fuzz.py ./view-asan N SEED FILE...`: damaged copies under sanitizers.

Third-party code and data: `third_party/ORIGIN.md`. What else could be taken
over: `BORROW.md`.
- `make font_fuzz && ./font_fuzz ROUNDS FONT...`: damaged TrueType and CFF
  fonts, every glyph drawn, under sanitizers.
