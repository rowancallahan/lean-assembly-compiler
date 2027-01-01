# Testing/viewer: a picture and PDF viewer for LeanBox

Plain C, no threads, no GPU. `view FILE PAGE WIDTH HEIGHT` reads a PDF, PNG or
JPEG and writes raw pixels and a PNG beside the file. `make` builds it,
`make asan` the checked build.

    readers -> one list of drawing orders (src/drawlist.h) -> one painter

| file | what |
|---|---|
| `src/raster.c` | outlines to coverage: exact area per pixel for straight edges, curves cut to within 0.04 px |
| `src/ttf.c`, `src/type1.c`, `src/font.c` | TrueType and Type 1 outlines, every read checked |
| `src/painter.c` | letter cache (4 positions per pixel across, whole baselines), x-heights and thin rules on whole rows, pictures area-averaged, a damage rectangle |
| `src/pdf_reader.c` | the PDF subset |
| `src/main.c`, `src/io.c` | the only files that call the system |

Environment: `VIEW_TIME=1` prints times, `VIEW_HINT=0` switches the row fitting
off, `VIEW_GAMMA=g` blends in v^g (default 1: the stored values; 1.4 and 1.8
made small dark text thin).

PDF: xref tables and streams, object streams, Flate, ASCII85, ASCIIHex, JPEG,
pages, text with embedded Type 1 and TrueType fonts (simple, and Type0 with
Identity encoding), fills, strokes, images, forms.

Not drawn, and named in the "not drawn:" line: CFF fonts, Type 3 fonts, fonts
that are not embedded (a box per letter), transparency and other ExtGState,
shadings, patterns, inline images, dashes, outline text. Clipping paths that
are not rectangles are cut to their box (named). Strokes have no round or
pointed joins (not named).

## Tests

- `testdata/pages/`: five Letter pages made here (LaTeX, LibreOffice,
  reportlab), `make.sh` remakes them, `FONTS.md` has the font licences.
- `pictures/`: three of them at 150 dpi as this viewer draws them.
- `compare.py OURS REF`: against `pdftoppm` renders.
- `fuzz.py ./view-asan N SEED FILE...`: damaged copies under sanitizers.

Third-party code and data: `third_party/ORIGIN.md`. What else could be taken
over: `BORROW.md`.
