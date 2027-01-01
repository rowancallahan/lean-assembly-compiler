#!/usr/bin/env bash
# check.sh FILE [OUTDIR]: see check.py
exec python3 "$(dirname "$0")/check.py" "$@"
