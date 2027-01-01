#!/bin/sh
# Reconstitutes Testing/viewer/testdata/corpus50/ from files already present in an
# installed TeX Live (texlive-base + the recommended/extra font and latex packages
# this repo's README lists), for the "50 real-world PDFs" viewer test.
#
# These PDFs are not ours to redistribute: they are documentation/example files
# belonging to various TeX Live packages (university logos, emoji sets, font
# sample sheets, etc.), each under that package's own license. This script copies
# them locally from an already-installed TeX Live rather than vendoring them in
# the repository. It verifies each copy's sha256 against MANIFEST.tsv and refuses
# a mismatch rather than silently using a different file.
#
# Usage: sh fetch_corpus50.sh [DEST_DIR]   (default DEST_DIR: ./corpus50)

set -eu
DEST="${1:-$(dirname "$0")/corpus50}"
MANIFEST="$(dirname "$0")/MANIFEST.tsv"
mkdir -p "$DEST"

missing=0
while IFS="$(printf '\t')" read -r texlive_path sha256 out_name; do
  case "$texlive_path" in "#"*) continue ;; esac
  if [ ! -f "$texlive_path" ]; then
    echo "MISSING (not installed): $texlive_path" >&2
    missing=$((missing + 1))
    continue
  fi
  got="$(sha256sum "$texlive_path" | cut -d' ' -f1)"
  if [ "$got" != "$sha256" ]; then
    echo "SHA MISMATCH (package updated since manifest?): $texlive_path" >&2
    echo "  expected $sha256, got $got" >&2
    missing=$((missing + 1))
    continue
  fi
  cp "$texlive_path" "$DEST/$out_name"
done < "$MANIFEST"

echo "Copied $(ls "$DEST" | wc -l) of 50 files into $DEST" >&2
if [ "$missing" -gt 0 ]; then
  echo "$missing file(s) missing or mismatched - install the TeX Live packages" \
       "listed in MANIFEST.tsv's paths, or regenerate MANIFEST.tsv if TeX Live" \
       "has moved on." >&2
  exit 1
fi
