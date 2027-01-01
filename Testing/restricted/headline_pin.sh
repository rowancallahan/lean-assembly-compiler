#!/bin/sh
# headline_pin.sh [--pin] : what the main theorems SAY. Fails unless the statements, and the
# definitions they are written in, print as in headline_statements.txt. Why: a new hypothesis makes a
# theorem weaker, and `#print axioms` does not see it.
# --pin rewrites the file: ONLY after the owner approved the change.
set -e
cd "$(dirname "$0")"
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
{
  echo 'import Restricted.KernelServes'
  echo 'import Restricted.KernelSafe'
  echo 'import Restricted.AlikeStatement'
  echo 'import Link.Proved'
  echo 'import Link.Learns'
  echo 'open Restricted.Kernel'
  echo 'set_option pp.fullNames true'
  echo 'set_option pp.funBinderTypes true'
  echo 'set_option pp.piBinderTypes true'
  echo '#check @safety'
  echo '#check @serves'
  # the same without the assumption NanoDoes (Link/Proved.lean)
  for n in nanoDoes changes_nothing no_panic not_stuck serves_all learns learns_nothing; do
    echo "#check @Link.$n"
  done
  for d in Safety Serves Right Says Untouched Shows First Image Step Reach Boot Fits NanoDoes \
      Returns InitDoes IoGives IoDoes PutDoes Asked Arrived atM Holds Present answerP; do
    echo "#print Restricted.Kernel.$d"
  done
  for d in Box.Driver.Good Box.Setup Box.may Box.Inside Box.callIn Box.World Box.errno Box.store \
      Box.bytes Box.blockAt; do
    echo "#print $d"
  done
  # the program learns nothing (AlikeStatement.lean)
  for d in Kernel.LearnsNothing Kernel.Goal Kernel.TwoStarts Kernel.SameEnd Kernel.Ran Kernel.Place \
      Kernel.Place.addr User StepTo idle tick Tick Kernel.clocked Kernel.window Kernel.winSize \
      QuietHooks QuietMemory QuietDevices SilentCancel LocalHooks; do
    echo "#print Restricted.$d"
  done
} > "$t/Pin.lean"
lake -f lakefile-link.toml env lean "$t/Pin.lean" > "$t/now.txt" || { cat "$t/now.txt"; exit 1; }
test "$(wc -l < "$t/now.txt")" -gt 100
if [ "$1" = --pin ]; then cp "$t/now.txt" headline_statements.txt; echo pinned; exit 0; fi
diff headline_statements.txt "$t/now.txt" || { echo "headline_pin: a main statement changed"; exit 1; }
echo "headline_pin: as pinned"
