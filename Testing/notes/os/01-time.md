# 1. Time

Marks: **[R: where]** read for this note, **[M]** from memory. "2024" = POSIX.1-2024. "LB" = LeanBox. "My view" = a judgment.

## What it is
The machine has counters that tick, and one battery clock (RTC) that survives power off. The system turns them into several "clocks": one says what date it is, others only measure how long something took.

## What programs rely on
* **Real time** (`CLOCK_REALTIME`): seconds and nanoseconds since 1970-01-01 00:00 UTC (the Epoch). It can be set, so it can jump, also backwards. [R: 2024 `clock_gettime`]
* **Monotonic** (`CLOCK_MONOTONIC`): from an unspecified start, never set, never backwards. Required since 2024. Timeouts must use it. [R: same]
* **Boot time** (`CLOCK_BOOTTIME`, Linux only): like monotonic, but also counts time asleep; monotonic does not. [R: systemd.timer(5); clock_gettime(2)]
* Relative sleeps do not change when the real clock is set; absolute deadlines on the real clock do. [R: 2024]
* File times, `make` (rebuild if the source is newer), logs, certificates, caches. [M]

## Traps
* Every day has exactly 86400 seconds in the Epoch count. Real UTC days sometimes have a leap second, so the count does not say how real seconds were spent; how the clock absorbs it is implementation-defined. [R: 2024 XBD 4.19] Linux can repeat or skip a second; TAI (no leaps) is a Linux-only clock. [R: clock_gettime(2), adjtimex(2)] Others smear it over a day. [M]
* Leap seconds: last one end of 2016, TAI-UTC = 37; the installed list expires 2027-06-28. [R: /usr/share/zoneinfo/leap-seconds.list, tzdata 2026f] Plan to stop adding them by 2035. [M]
* 2038: a signed 32-bit count ends at 2038-01-19 03:14:07 UTC. [R: clock_gettime(2); 2024 `time`] It hides in disk formats and protocols, not only in `time_t`. FAT stores local time in 2-second steps, years 1980-2107. [M]
* Time zones are politics. The rules are a data package (tzdata), changed several times a year. [M] A program reads `TZ`, else a system default. [R: 2024 XBD 8, TZ] Files are binary "TZif"; version 2 on has 64-bit times. [R: tzfile(5)]
* A local time can occur twice or not at all (summer time changes). [M] The sign in `TZ` is reversed: positive means west of Greenwich. [R: 2024 XBD 8]
* The RTC may hold UTC or local time (Windows habit), and may be wrong or empty. A calendar timer then fires at odd moments. [R: timedatectl(1), systemd.timer(5)]
* Who sets the clock: only privileged code [R: 2024, "appropriate privileges"]; normally a network time daemon (NTP), which slews (runs faster/slower) or steps. [M; systemd-timesyncd(8) is one]
* NTP without authentication lets the network choose your date. [M]

## Time as input of a proved program
A pure program gets time only as an argument. Then its theorems hold for every time, including a wrong or backwards one. A theorem that needs "time goes forward" must assume it of the monotonic clock only, and name that assumption.

## Time as a leak
LB takes the processor's clock away from programs (`rdtsc` faults). What is left: timer interrupts visible through segment registers, how long its own requests take, the 10 s limit. No theorem is about time. [R: keep_round1_sandbox SANDBOX.md "Time"] Giving programs a fine clock makes cache attacks much easier; a coarse date given once at start adds little. My view.

## Smallest promise for LB
1. "A program learns the time only if its rights say so, and then it is one number, fixed at start: two runs with the same number, inputs and allowed blocks give the same answers."
2. Later: "successive answers of the monotonic request never decrease."
Promise nothing about the date being right.

## Owner decides
* May programs read time at all; only at start or by request; how fine.
* Which clock the system's own 10 s limit uses (today: the processor's counter [R: SANDBOX.md]).
* Stored format: signed 64-bit seconds UTC plus nanoseconds (my view: yes, everywhere, from day one).

## Can wait
Time zones (print UTC), leap seconds (document: ignored), NTP, setting the clock, suspend, CPU-time clocks, sleep and timers.
