#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""measure.py NAME COMMAND..: runs it, prints NAME, the seconds and the peak memory; its exit code"""
import resource, subprocess, sys, time
t = time.time()
r = subprocess.run(sys.argv[2:])
print(f"{sys.argv[1]}: {time.time() - t:.1f} s, peak {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024} MB{'' if r.returncode == 0 else f', FAILED ({r.returncode})'}", flush=True)
sys.exit(r.returncode != 0)
