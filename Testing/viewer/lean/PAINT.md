# The painter in Lean: what the right picture is

## The definition (`Paint.lean`, top half)

- A **shape** is a set of closed polygons. Corners are rational numbers, in
  pixels. (Curves are not here: they are cut into lines first.)
- A point is **in** the shape if the shape goes around it: walk left from the
  point and count the edges passed, +1 for an edge going down, -1 for one going
  up. Rule "nonzero": in if the sum is not 0. Rule "even-odd": in if it is odd.
- Each pixel gets a regular grid of `nx * ny` **sample points**.
- The pixel's **grey** is the share of its sample points that are in the shape,
  times 255, rounded, halves up.

That is `picture`. It looks at every sample and every edge, so it is slow.

## Curves (`Curve.lean`, part of the definition)

A curved shape means the polygon this rule makes of it. A curve is cut at
`t = k/n` into `n` straight lines, each cut point rounded to the nearest 1/256
pixel, halves up. `n` is the first of 1, 2, 4, ..., 64 with `d <= 40 n²`
(quadratic) or `3 d <= 40 n²` (cubic), where `d` is the largest second
difference of the control points in x or y, in 1/256 pixel. No bound on the
distance between curve and polygon is proved.

## The faster way (`pictureFast`)

On one row of samples, find where each edge crosses the row, and for each
crossing the first sample at or right of it. Sort these. All samples between two
neighbours are in or out together, so add them in one step.

## Proved

`pictureFast_eq`: for every shape, both rules, every pixel and every grid with
`nx > 0`, `pictureFast = picture`. Exactly equal, not merely within one step.
Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## The quick one (`Quick.lean`)

Corners are whole numbers in **1/256 of a pixel**, 16 x 16 samples, `Array` and
`ByteArray`, no `Rat`. Per pixel row it keeps only the edges that reach into the
row (a filter, not an incrementally kept list), sorts each sample row's
crossings, and adds spans. A page is many shapes (letters, rules), each painted
in place inside its bounding box.

Proved (`Proof.lean`, `PageProof.lean`):
- `render_eq`: every pixel of the `w x h` picture of one shape is `picture`'s.
- `paintAll_eq`: every pixel of a page of shapes, painted in place, is what you
  get by blending each shape's `picture` over white in order. This includes that
  nothing lies outside a shape's box.

Measured (`build.sh`, then `VIEW_PAINTER=lean/paintpage ./view ...`), Letter page at 150 dpi, one core of a cloud VM, painting
cutting curves and painting (not reading the file): six test pages **45 to
580 ms** (LaTeX two columns, 3748 letters: 490 to 580). That is without the letter cache; with it see `README.md`.
Against the C painter (`compare_page.py`): largest difference 12 to 20 grey
steps, mean over inked pixels 1.2 to 1.7, under 0.2 % of pixels over 8.

Not the same as the C page: the C code reads the PDF and the fonts and places
the letters (with its row fitting); one grey per shape (no colour); pictures and
clip paths are left out.

## The letter cache (`Cache.lean`, `CacheProof.lean`)

Proved: the picture of a shape moved by whole pixels is the moved picture
(`picture_shift`), and drawing painted letters at their places gives the
definition's pixels (`drawUses_get`, `paintUses_eq`). `README.md` says what to
call. A picture painted by it: `../pictures/lean_latex10two_150dpi.png`.

## Tested, not proved

The sample share is not yet the exact share of the pixel's **area**.
`Area.lean` computes the area share as a rational number; `run.sh` compares on
300 random polygons of 8 x 8 pixels (LeanBox's C rasterizer included):

- 200 triangles: the C rasterizer is within **1 grey step** of the exact area on
  all 12800 pixels. 64 x 64 samples are within 2 steps of the C pictures, 16 x 16
  within 8.
- 100 pentagons that may cross themselves: the C rasterizer differs by up to
  **128 steps** (127 of 6400 pixels by more than 1). It adds up signed areas, so
  where a shape's parts overlap or turn opposite ways inside one pixel, they add
  or cancel. FreeType and stb_truetype work the same way.
- `pictureFast` = `picture` at 16 x 16 on all 300 (as the theorem says).

## Open

- The area share as the definition, and a theorem that a fast version is within
  one step of it. It needs area in Lean core (no mathlib).
- A proof about the C rasterizer's method (running sum of signed areas), which
  can only hold for shapes that do not overlap themselves.
- A distance bound for the curve rule; colour.
- nano cannot compile this yet: it uses `Int`, lists and structures.

## Run

    LEAN=/path/to/lean ./run.sh      # Lean 4.35.0-rc3, about 2 minutes; ./build.sh for paintpage
