#!/usr/bin/env python3
"""Compare a rendered page against a reference (e.g. pdftoppm's) by dark-pixel
placement. Per the coordinator: "the share of dark pixels that lie within 2
pixels of a dark pixel of the other one, in both directions."

Both images must be the same pixel dimensions (render both at the same
WIDTH/HEIGHT rather than resizing — resizing blurs and skews this metric).

Usage: compare.py OURS.png REF.png [--dark-threshold 128] [--radius 2]
Prints: ours_covered_by_ref, ref_covered_by_ours (each a fraction in [0,1]).
"ours_covered_by_ref" = share of OUR dark pixels within `radius` of some dark
pixel in REF (how much of what we drew is where it should be).
"ref_covered_by_ours" = share of REF's dark pixels within `radius` of some
dark pixel in OURS (how much of what should be there, we actually drew).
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ours")
    ap.add_argument("ref")
    ap.add_argument("--dark-threshold", type=int, default=128)
    ap.add_argument("--radius", type=float, default=2.0)
    args = ap.parse_args()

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


if __name__ == "__main__":
    main()
