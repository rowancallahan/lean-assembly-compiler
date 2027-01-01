<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The tools of Alpine Linux in the sandbox
(The folder is called `gnu` from the first plan; no GNU tool is built here: the owner wants no GPL-3 programs.)
busybox 1.38.0 (GPL-2.0-only) as Alpine 3.25 ships it: its source, patches and config (aports ee525bf), linked with `libc/`. **Untrusted code:** the box keeps it harmless, and only tests speak for its answers. No compiled program is in the repository.

    gnu/build.sh DIR                  # needs what libc/README.md names, and musl-tools; DIR/box/{busybox,nawk}, DIR/linux/ the same; 3 minutes
    gnu/test.py OUT DIR               # after sandbox/build.sh OUT ../nano: the cases of cases.py in the sandbox and on Linux; 5 minutes
    gnu/suite.py OUT DIR              # busybox's testsuite and One True AWK's tests, the same way; 15 minutes

Our changes to Alpine: `busybox.applets` (every applet that is not named there is off), and in `build.sh`: static, no PIE, no utmp/suid; `patch ed vi base32 crc32 tsort` on, which Alpine has off. At the prompt: `r:2 busybox sed s/a/b/ FILE`.

One True AWK (github.com/onetrueawk/awk, 72e9b56, Lucent licence) is built too. `run.py` runs a case in both places; `testing.sh` stands in for the testsuite's own while the tests are collected; `args.c` is in front of busybox in the test build only, since the prompt has no quotes. What works: `TOOLS.md`.
