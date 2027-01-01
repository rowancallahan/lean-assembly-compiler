#!/bin/sh
# Makes the test pages (needs pdflatex, soffice, python3 with reportlab,
# and the Liberation fonts).  Run in an empty directory.
set -eux
here=$(cd "$(dirname "$0")" && pwd)
python3 "$here/gen.py"
pdflatex -interaction=batchmode latex10two.tex
pdflatex -interaction=batchmode latex11one.tex
soffice --headless --convert-to pdf office12one.fodt office10two.fodt
python3 "$here/rl.py"
xelatex -interaction=batchmode "$here/xelatex.tex"
