# The painter as a Lean library

Lean core and `Std`, no mathlib (Lean 4.35.0-rc3). It paints shapes in greys on
a picture of one byte per pixel, and it is proved to give the pictures of a
short definition (`PAINT.md`, `Paint.lean`). Reading fonts and files is not part
of it.

Units: corners are whole numbers in 1/256 of a pixel; x to the right, y down.
`import Cache` for the code, `import CacheProof` for the theorems.

## What you call

**1. `flatten (cs : List Contour) : QShape`** (`Curve.lean`). Outlines made of
lines, quadratic and cubic curves become polygons.
*Promise:* none beyond the rule itself, which is the definition of a curved
shape (`PAINT.md`). No bound on the distance to the curve is proved.

**2. `paint rule shape grey w h pic : ByteArray`** (`Quick.lean`). One shape, in
one grey, over a `w * h` picture.
*Promise* (`paint_get`, `paint_size`): pixel `(i, j)`, old value `u`, becomes
`blend u grey (picture rule shape i j)`: the shape's coverage from the
definition, blended. The size is unchanged. Parts outside the picture are cut off.

**3. `stampsOf letters`, then `drawUses stamps w h uses pic`** (`Cache.lean`).
`letters` is an array of (rule, shape); each is painted once. A use is (letter,
`dx`, `dy` in whole pixels, grey). For text, scrolling, a terminal: keep the
stamps, call `drawUses` for what changed.
*Promise* (`drawUses_get`, `drawUses_size`): each pixel gets, use by use, the
definition's coverage of that letter **moved** by `(dx, dy)`, blended over what
was there. It rests on `picture_shift`: the picture of a shape moved by whole
pixels is the moved picture. A letter number outside the array draws nothing.

**4. `paintUses w h letters uses : ByteArray`**. The same on a new white page.
*Promise* (`paintUses_eq`): every pixel is the definition's.

All theorems: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.

## What you do not get

- Colour, transparency, pictures, clip paths, strokes (give a stroke as a
  shape).
- Positions finer than a whole pixel when moving: a letter at a quarter pixel is
  a different shape, and so a different letter in `letters`.
- A proof about speed or memory. `pic` is changed in place only if you hold no
  other reference to it; otherwise Lean copies it at each write.
- Large sizes: the work is proportional to the sample rows (16 per pixel row)
  times the edges reaching them. Nothing limits the numbers you pass in.

## Measured

Compiled Lean, one core of a cloud VM, `./build.sh` then the viewer with
`VIEW_PAINTER=lean/paintpage`:

| what | first time (stamping and drawing) | each further drawing |
|---|---|---|
| Letter page at 150 dpi, six test pages (238 to 4216 shapes) | 49 to 500 ms | 0.5 to 8 ms |
| 80 x 25 screen of source text (543 letters) | 9 ms | 0.4 ms |
| 80 x 25 screen with every cell filled (2000) | 28 ms | 1.8 ms |

Tests and proofs: `LEAN=.../bin/lean ./run.sh`.
