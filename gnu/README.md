<!-- SPDX-License-Identifier: GPL-2.0-only -->
# The tools of Alpine Linux in the sandbox
(The folder is called `gnu` from the first plan; no GNU tool is built here: the owner wants no GPL-3 programs.)
busybox 1.38.0 (GPL-2.0-only) as Alpine 3.25 ships it: its source, patches and config (aports ee525bf), linked with `libc/`. **Untrusted code:** the box keeps it harmless, and only tests speak for its answers. No compiled program is in the repository.

    gnu/build.sh DIR                  # needs what libc/README.md names, and musl-tools; DIR/box/busybox and DIR/linux/busybox
    gnu/test.py OUT DIR               # after sandbox/build.sh OUT ../nano: every case in the sandbox and on Linux; 4 minutes

Our changes to Alpine: `busybox.applets` (every applet that is not named there is off), and in `build.sh`: static, no PIE, no utmp/suid; `patch ed base32 crc32 tsort` on, which Alpine has off. At the prompt: `r:2 busybox sed s/a/b/ FILE`.
