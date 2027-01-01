# viewer: a first picture/PDF viewer for LeanBox

First version per the owner's 2027-01-01 order (relayed via the coordinator) and
`Testing/notes/APPS_LADDER.md` (on `keep_round1_extras`): one plain C program, no
threads, no network, static with musl. `view FILE PAGE WIDTH HEIGHT` reads a file
(PNG, JPEG, or a small subset of PDF) and writes raw pixels plus a PNG, so a human
can look at the result.

Shape (from APPS_LADDER.md): one small list of drawing orders in the middle (fill
a path, place a picture, clip, move and scale). Each format is a READER, from bytes
to that list; one PAINTER turns the list into pixels. Reading and drawing are kept
apart from the calls to the system (open/read/write), in two small functions, since
this will later run inside LeanBox, which hands it the file and a picture to fill.

PDF support is deliberately small: objects, xref tables/streams, Flate, pages, text
operators (with font widths/encodings), lines, filled paths, images. What it does
not know, it skips — and says so: one line at the end, "not drawn: ...", never a
silent gap. It must never crash or loop forever on a broken file (size/recursion/
object-count limits throughout; fuzzed with sanitizers).

Third-party code taken over unchanged is in `third_party/`, pinned to an exact
commit, with its license and origin recorded in `third_party/ORIGIN.md`. No MuPDF
(AGPL), nothing under GPL v3, no code copied from Poppler or Xpdf.

`testdata/tex/` holds three PDFs made by TeX here (plain TeX, LaTeX with a formula,
LaTeX with an embedded picture) plus `testdata/ref/`, their reference renders from
`pdftoppm`, to compare text placement within a few pixels. `testdata/corpus50/` is
50 real-world PDFs already present on this machine (TeX Live's own documentation
and examples), for the "share that opens" test — most are expected to render badly
or not at all at this stage; that is fine.
