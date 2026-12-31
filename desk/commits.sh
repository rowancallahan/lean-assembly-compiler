# SPDX-License-Identifier: GPL-2.0-only
# commits.sh, to be sourced: `at DIR COMMIT` stops the script if DIR stands elsewhere or a file in it is changed. nano: `cdec48c6`; Kraken: `120924f9`
at() { local c; c=$(git -C "$1" rev-parse HEAD) || exit 1; [ "$c" = "$2" ] || { echo "WRONG COMMIT: $1 stands at $c, not $2"; exit 1; }; git -C "$1" diff --quiet HEAD || { echo "CHANGED FILES in $1"; exit 1; }; }
nano_at() { at "$1" cdec48c6ded4c0fd603a08db4990624773d4cbe3; }
kraken_at() { at "$1" 120924f904a2c541a446c2cd898a24b44c0181a7; }
