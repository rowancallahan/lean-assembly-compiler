# What to take over from existing renderers

Sources read 2027-01-01, against `src/` as it was between 17:52 and 17:55 UTC (still changing). Nothing was built or timed.
Not read: PDFium (`pdfium.googlesource.com` refused by network settings, 403); pixman and Poppler (their
`archive.ubuntu.com` pool directories returned 403). libschrift was not found in the Ubuntu pool; read from its GitHub tag.

| Candidate, version read | What it does better than ours | Licence | Choice |
|---|---|---|---|
| FreeType 2.14.3, `smooth/ftgrays.c` | Builds alone. Keeps only edge cells and fills spans; `gray_convert_glyph` works in bands in fixed memory. Ours (`raster_resolve`) walks a float for every pixel of the box. | FTL | leave (ours is enough for letters) |
| FreeType, `autofit/aflatin.c` (light mode) | `af_latin_metrics_scale_dim` rounds x-height up from .375 px (not .5), and from about .19 with `increase-x-height`; it limits the shift to under 2 px. Also fits baseline, cap height, overshoots ("blue zones") and horizontal stems. Ours (`draw_glyph`) rounds the baseline and snaps x-height (up to 14 px), nothing else. | FTL | take the idea: map y piecewise between baseline, x-height, cap height |
| FreeType, `af_loader_compute_darkening` (`afloader.c`), `psaux/psfont.c` | Thickens thin stems at small sizes. Curve (stem x ppem, amount, per 1000 em): (500,400) (1000,275) (1667,275) (2333,0). Meant for linear blending, so only with `gamma` > 1. | FTL | take the idea, later; judge by eye |
| FreeType, `cff/`, `type1/`, `psaux/` | Reads CFF, which we skip ("cff-font"); full Type 1 including `seac`. | FTL | leave unless the stb route fails (large) |
| stb_truetype 1.28 (already in `third_party/`) | Has a CFF Type 2 interpreter (`stbtt__run_charstring`). It expects an sfnt wrapper and gives the CFF data a 512 MB bound, so bare CFF needs its own entry point with the true length. Header says not safe for untrusted fonts. | MIT or public domain | take the CFF part, adapt, fuzz |
| libschrift 0.10.2, `schrift.c` | Nothing we need: checked TrueType reads and dense area/cover raster, like `ttf.c` and `raster.c`. | ISC | leave |
| fontdue 0.9.5; font-rs 0.1.3 | SIMD running sum and line setup (`platform/`, `accumulate.*`). | MIT/Apache/zlib; Apache-2.0 only | take the idea if profiling shows `raster_resolve` |
| ab_glyph_rasterizer 0.1.10 | Same method as ours. | Apache-2.0 only | leave |
| Pathfinder (`pathfinder_content` 0.5.0, `stroke.rs`) | `OutlineStrokeToFill`: joins and caps. Its renderer is tiled and GPU-oriented. | MIT/Apache | leave |
| AGG 2.2 (inside aggdraw 1.5.0) | `agg_vcgen_stroke.h`, `agg_vcgen_dash.h`: joins, caps, dashes. Ours (`stroke_segment`) draws each segment alone and skips dashes. | AGG 2.2 permissive notice | take the idea (or these files) |
| Cairo 1.18.4, `cairo-image-compositor.c` | `fill_boxes`: pixel-aligned rectangles bypass the rasterizer. Ours sends every rectangle through `raster.c`. | LGPL-2.1 or MPL-1.1 | take the idea only |
| pdf.js 6.5.438, worker | `XRef.indexObjects`, retried when a later lookup fails; ours (`brute_force_scan`) runs only if the xref fails up front. `Type1Parser` reads `lenIV`, `seac`; ours does neither, and `type1.c` never reads `/FontMatrix`. | Apache-2.0 (not with GPL-2.0-only) | take the idea |
| pdf.js `standard_fonts/Foxit*` (220 KB) | Stand-ins for fonts a PDF does not embed. The `.pfb` files hold bare CFF. Skip the Liberation fonts there (GPL-2 based). | BSD-style (from PDFium) | take unchanged, after CFF works |
| Xpdf 3.04, `XRef::constructXRef`, Splash `strokeAdjust` | Nothing large: we already rescan and snap thin rectangles. | GPL-2.0 or 3.0 (reading only) | leave, take no code |

Licence point to settle first: FTL and Apache-2.0 do not combine with GPL-2.0-only. If the PDF reader ever takes
GPL-2.0-only code, FreeType or Apache code cannot be in the same program. FTL also requires a credit in the documentation.
Nothing GPL is recommended here.

## Order of value

1. Read CFF (stb's interpreter): whole fonts are missing today; this also allows the Foxit stand-ins.
2. Crispness: fit cap height as well as baseline and x-height, and round x-height up more readily.
3. Broken or unusual files: `/FontMatrix`, `lenIV`, `seac` in `type1.c`; rescan the file when an object lookup fails.
4. Stroke joins, caps and dashes after AGG 2.2.
5. Speed, only after timing the 50 ms / 5 ms goals: direct rectangle fill, then a SIMD running sum. Stem darkening last.
