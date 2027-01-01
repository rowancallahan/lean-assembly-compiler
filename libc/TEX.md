<!-- SPDX-License-Identifier: GPL-2.0-only -->
# TeX in the box: a study. Nothing in LeanBox.
Source: TeX Live 2023 (Ubuntu's `texlive-bin_2023.20230311.66589`). Page: one line of text and a displayed integral. Files read and sizes of PDF tools: Ubuntu's binaries under `strace`. No script of the study is kept as a test.

## Which TeX
| | language | licence | pulls in | |
|---|---|---|---|---|
| **TeX** (Knuth's `tex.web`, through web2c) | C (generated) | `tex.web`: Knuth's own (free; a changed file must have another name); web2c public domain in the main; kpathsea LGPL-2.1+ | zlib | **built, static, with musl** |
| pdfTeX | C **and C++** | GPL-2.0+ | libpng, zlib, xpdf (GPL-2.0 or 3.0, from memory) and `libstdc++` | not built: we have no C++ library |
| dvipdfmx (makes PDF from TeX's DVI) | C | GPL-2.0+ | libpng, zlib, libpaper | not built, not measured |

No GPL 3 is needed: GPL-2.0+ and "2 or 3" can be taken as 2. The smallest way to a PDF is TeX and then dvipdfmx, two runs. I did not find a smaller engine that writes PDF itself in plain C; I looked no further than TeX Live.

## `tex`, measured
| | |
|---|---|
| program, stripped | 324 KB (Linux, with musl); **454 KB with our library**: fits 1 MiB |
| memory | asks for 40 MB in one piece at the start (`main_memory`); about 43 MB mapped in all, most of it never touched. The library gives 16 MiB. Smaller numbers in `texmf.cnf` did not change the 40 MB |
| calls with our library | `pread`, `write`, `lseek`, exit; `fork` once, when it did not find its format and wanted to make one |
| writes | `p.log` and `p.dvi` (732 bytes). **With our library it stops here: "I can't write on file `p.log'"**, no file can be made |
| needs besides | its own name as a file (kpathsea asks for the program's folder), `texmf.cnf` or it looks in many places |

## Files for the one page
| | files read | bytes | format | PDF |
|---|---|---|---|---|
| plain TeX (DVI) | 6: two `texmf.cnf`, `tex.fmt`, the input, own log and DVI | 0.34 MB | 304 KB | |
| pdfTeX, plain | 16: also 8 Type 1 fonts and `pdftex.map` | 0.49 MB | 127 KB | 66 KB |
| LaTeX (DVI) | 11: also `article.cls`, `size10.clo`, a `.def`, `.aux` | 6.7 MB | **6.8 MB** | |
| pdfLaTeX | 20 | 7.1 MB | 6.8 MB | 73 KB |

Besides, both read the `ls-R` file lists on Linux; not needed with a short path. LaTeX reads 4 or 5 files more than TeX, and a format twenty times as large.

**Built into the program:** plain TeX reads no font metrics (they are in the format), so the format (0.3 MB) could stand in the library's list of built-in files: a program of about 0.8 MB, by adding the sizes; not tried. The fonts for PDF add 0.26 MB. LaTeX's format does not fit into 1 MiB.

## DVI, for a viewer before any PDF
The one-page text with a formula: a DVI file of **732 bytes**. It names 8 fonts (`cmr10 cmr7 cmr5 cmmi10 cmmi7 cmsy10 cmsy7 cmex10`); as PK bitmaps at 600 dpi (`ljfour`) they are **88 KB** together (the same as Type 1: 237 KB).

**Since:** files in the program's memory (`memfiles.c`) are there; with them `tex` writes `p.dvi` and `p.log` on Linux with our library, as the ordinary TeX does (`mem/test.py`). In the sandbox `tex --keep=p.dvi=/w0` leaves the DVI in a space of `w:`, the same bytes as Linux's TeX but for the date.

## What LeanBox would need
Making and writing files (the same lack as for Python); memory for one program: 40 MB in one piece of the 43, and the library must give it; for PDF a second program run after the first; for LaTeX 7 MB of files on the volume.
