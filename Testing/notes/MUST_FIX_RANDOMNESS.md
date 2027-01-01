# MUST FIX BEFORE SHIPPING: random numbers have to be mixed
**Open.** The owner, 2027-01-01: "put an important reminder before shipping that we must add mixing".

**Today:** programs in LeanBox get random numbers from ONE source, the processor's `rdrand`. Good enough for trying things out. **Not** for keys, passwords, disk encryption or connections that somebody relies on.

**Why:** nobody can check this generator from outside. Some AMD processors gave the same number for ever, and reported success. If it fails or was built badly, every key made with it is weak, and nothing looks wrong.

**What has to be there before anything is shipped:**
1. Several sources mixed by a cryptographic function, so that the result is good if ONE of them is: `rdrand`/`rdseed`, the firmware's generator (`EFI_RNG_PROTOCOL`), the times of keys and of the disk, a seed kept on the disk and replaced at each start.
2. No number before enough has been collected: wait or refuse, never a weak answer.
3. In the system, behind one request, not in each program's library; the seed on the disk is readable by no program.
4. What can be proved: the mixing is the function in the specification; no program reads the state. What cannot: that a source is random. That stays an assumption and is named.
5. Look at what Linux does (`drivers/char/random.c`, GPL-2.0) and give credit.

**Until then** nothing may be called ready that makes or uses keys: SSH, OpenSSL. (The encrypted disk does not use it: its key and salt are made by `disk.py` on another computer.) Look for this file before every release.
