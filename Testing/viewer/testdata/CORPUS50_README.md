# corpus50: the "share that opens" real-world PDF test

These are NOT our files: they are documentation/example PDFs belonging to
various TeX Live packages (university logos, emoji glyph sheets, font sample
sheets, etc.), each under that package's own license, some of which may not
permit redistribution. This repository is public under Apache-2.0, so they
are not vendored here (and were removed from this branch's git history).

`MANIFEST.tsv` instead records, for each of the 50 files: its path inside an
installed TeX Live, its sha256, and the local filename the viewer's tests use.
`fetch_corpus50.sh` copies them from an installed TeX Live into `corpus50/`
(gitignored), verifying each file's hash before using it.

To regenerate: `apt-get install texlive-base texlive-latex-base
texlive-latex-extra texlive-fonts-recommended` (or whatever set of packages
provides them, see MANIFEST.tsv's paths), then `sh fetch_corpus50.sh`.
