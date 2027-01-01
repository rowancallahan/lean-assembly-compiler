# Fonts embedded in testdata/tex/*.pdf

These three PDFs were generated here, by us, with plain TeX and LaTeX (see
`Testing/viewer/README.md`), so they are ours to commit outright — but the
glyphs they embed are not: TeX's own Computer Modern fonts, subset and
embedded by `pdftex`/`pdflatex` as Type 1 (`/FontFile`), confirmed with
`pdffonts`:

| file | fonts embedded (subset, Type 1, builtin encoding) |
|---|---|
| plain.pdf | CMR10, CMMI10, CMR7 |
| latex1.pdf | CMR10, CMR7, CMEX10, CMMI10 |
| picdoc.pdf | CMR10 |

CMR (Computer Modern Roman), CMMI (Computer Modern Math Italic), and CMEX
(Computer Modern math extension) are Donald Knuth's original Computer Modern
family, redistributed by the `amsfonts` TeX Live package under the SIL Open
Font License (OFL) — free to embed, subset, and redistribute, including in
a subsetted/embedded form inside a PDF such as these.
