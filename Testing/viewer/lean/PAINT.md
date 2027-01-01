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

## The faster way (`pictureFast`)

On one row of samples, find where each edge crosses the row, and for each
crossing the first sample at or right of it. Sort these. All samples between two
neighbours are in or out together, so add them in one step.

## Proved

`pictureFast_eq`: for every shape, both rules, every pixel and every grid with
`nx > 0`, `pictureFast = picture`. Exactly equal, not merely within one step.
Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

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
- Curves, the letter cache, blending.
- Compiled by ordinary Lean only: nano cannot compile arrays yet, and this code
  uses lists and rationals, so it is not meant to be quick. Its speed was not
  measured.

## Run

    LEAN=/path/to/lean ./run.sh      # Lean 4.35.0-rc3, about 2 minutes
