#!/usr/bin/env python3
"""Compare a rendered page against a reference (e.g. pdftoppm's) by dark-pixel
placement. Per the coordinator: "the share of dark pixels that lie within 2
pixels of a dark pixel of the other one, in both directions."

Both images must be the same pixel dimensions (render both at the same
WIDTH/HEIGHT rather than resizing — resizing blurs and skews this metric).

Usage: compare.py OURS.png REF.png [--dark-threshold 128] [--radius 2]
                   [--bbox X0,Y0,X1,Y1] [--strict-only]
Prints: ours_covered_by_ref, ref_covered_by_ours (each a fraction in [0,1]).
"ours_covered_by_ref" = share of OUR dark pixels within `radius` of some dark
pixel in REF (how much of what we drew is where it should be).
"ref_covered_by_ours" = share of REF's dark pixels within `radius` of some
dark pixel in OURS (how much of what should be there, we actually drew).

Also prints strict_mean_grey_diff: the coordinator's stricter check added
after the tolerant 2px metric missed a real bug (antialiasing gaps that
scored ~0.99 despite a broken "+"/"=" glyph). This is a direct per-pixel
grey-value difference -- NO positional tolerance at all -- restricted to
--bbox if given (e.g. the text's own bounding box), else the whole image.
0.0 = identical greyscale values pixel-for-pixel; higher is worse. Reported
in [0,1] (grey values normalized by 255).
"""
import sys
import argparse
import numpy as np
from PIL import Image
from scipy.ndimage import distance_transform_edt


def dark_mask(path, threshold):
    im = Image.open(path).convert("L")
    arr = np.asarray(im, dtype=np.uint8)
    return arr < threshold, arr.shape


def coverage(src_mask, dst_mask, radius):
    if not src_mask.any():
        return float("nan"), 0
    dist_to_dst = distance_transform_edt(~dst_mask)
    covered = src_mask & (dist_to_dst <= radius)
    n = src_mask.sum()
    return covered.sum() / n, int(n)


def strict_mean_grey_diff(ours_path, ref_path, bbox=None):
    """Mean |ours-ref| grey-value difference, pixel-for-pixel, no tolerance.
    bbox, if given, is (x0,y0,x1,y1) in pixel coordinates (x1,y1 exclusive)."""
    a = np.asarray(Image.open(ours_path).convert("L"), dtype=np.float64)
    b = np.asarray(Image.open(ref_path).convert("L"), dtype=np.float64)
    if bbox:
        x0, y0, x1, y1 = bbox
        a = a[y0:y1, x0:x1]
        b = b[y0:y1, x0:x1]
    diff = np.abs(a - b) / 255.0
    return float(diff.mean()), diff.shape


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ours")
    ap.add_argument("ref")
    ap.add_argument("--dark-threshold", type=int, default=128)
    ap.add_argument("--radius", type=float, default=2.0)
    ap.add_argument("--bbox", type=str, default=None,
                     help="X0,Y0,X1,Y1 pixel box to restrict strict_mean_grey_diff to")
    ap.add_argument("--strict-only", action="store_true",
                     help="skip the tolerant dark-pixel-coverage metric, print only the strict one")
    args = ap.parse_args()

    bbox = None
    if args.bbox:
        bbox = tuple(int(v) for v in args.bbox.split(","))
        if len(bbox) != 4:
            print("ERROR: --bbox needs X0,Y0,X1,Y1", file=sys.stderr)
            sys.exit(1)

    if not args.strict_only:
        ours_mask, ours_shape = dark_mask(args.ours, args.dark_threshold)
        ref_mask, ref_shape = dark_mask(args.ref, args.dark_threshold)
        if ours_shape != ref_shape:
            print(f"ERROR: size mismatch {args.ours}={ours_shape} vs {args.ref}={ref_shape}; "
                  f"render both at the same WIDTH/HEIGHT before comparing.", file=sys.stderr)
            sys.exit(1)

        o2r, n_ours = coverage(ours_mask, ref_mask, args.radius)
        r2o, n_ref = coverage(ref_mask, ours_mask, args.radius)

        print(f"{args.ours}  vs  {args.ref}  (size {ours_shape[1]}x{ours_shape[0]}, "
              f"radius {args.radius}px, dark<{args.dark_threshold})")
        print(f"  ours_covered_by_ref: {o2r:.4f}  ({n_ours} dark pixels in ours)")
        print(f"  ref_covered_by_ours: {r2o:.4f}  ({n_ref} dark pixels in ref)")

    sgd, shape = strict_mean_grey_diff(args.ours, args.ref, bbox)
    bbox_desc = f"bbox={bbox}" if bbox else "whole image"
    print(f"  strict_mean_grey_diff: {sgd:.4f}  ({shape[1]}x{shape[0]} px, {bbox_desc}, no positional tolerance)")


if __name__ == "__main__":
    main()
