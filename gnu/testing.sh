# SPDX-License-Identifier: GPL-2.0-only
# In place of busybox's testsuite/testing.sh while suite.py collects: `testing` writes down what it was asked and runs nothing. $LOG, $APPLET from outside.
export FAILCOUNT=0 SKIP=
export ECHO=echo
optional() {
  SKIP=
  while test "$1"; do
    case $1 in
      "!"*) case "${OPTIONFLAGS}" in *:${1#!}:*) SKIP=1; return;; esac;;
      *) case "${OPTIONFLAGS}" in *:$1:*) ;; *) SKIP=1; return;; esac;;
    esac
    shift
  done
}
testing() {
  [ $# -eq 5 ] || exit 1
  local d; d=$(mktemp -d "$LOG/c.XXXXXX")
  printf %s "$APPLET" > "$d/suite"; printf %s "${1:-$2}" > "$d/name"; printf %s "$2" > "$d/cmd"
  echo -ne "$3" > "$d/want"; echo -ne "$4" > "$d/input"; echo -ne "$5" > "$d/stdin"
  [ -z "$SKIP" ] || touch "$d/skip"
  mkdir "$d/files"; find . -maxdepth 1 -type f -size -64k ! -name input ! -name testing.sh -exec cp {} "$d/files/" \;
}
