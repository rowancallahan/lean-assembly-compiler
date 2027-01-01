# Energy, sleep and hibernate: notes for much later
Owner, 2027-01-01: "once we have a good spec and the OS working": drivers for processor and battery, less use of the battery, hibernate and deep sleep, and a record of what used how much. After the spec is locked; nothing to build now.

**Pieces.** Processor: rest whenever nobody computes, deeper rest states, lower speed (in the core; small). Battery and screen brightness: through the board's own small controller; the usual way is ACPI, whose tables contain little programs, so an interpreter for untrusted code: in a box, or a small driver for the one board. Devices: each driver switches its own off.
**What uses most when idle:** the screen and its light; then a processor that cannot rest (one busy program or often waking timers is enough), Wi-Fi, disk, USB. Under load the processor. To be measured on the T480; idle figures of 4 to 10 W in forums differ by machine and setting.
**Recording.** Battery: watts for the whole machine, slowly. Processor: energy counters (RAPL) for processor, graphics, perhaps memory, about each ms; not the screen, Wi-Fi or disk. Per program: counter at each switch, the difference goes to the one that ran; the rest (screen, devices) by switching things on and off and comparing. Show it as "processor part" and "rest", not as an exact truth.
**Safety.** The counters leaked keys (PLATYPUS, 2020): readable only by one trusted service, which gives rounded, slow numbers. Each new sleep way is a new way to start: it must come back into a state that the theorems know.
| | memory | uses | safety |
|---|---|---|---|
| sleep (S3) | stays powered | little, for days not weeks | the disk key stays in memory unless deleted and asked again at waking |
| hibernate (S4) | written to the disk, then off | nothing | the picture of the memory encrypted and with a proof against change; the password at waking; an old picture must not be accepted again |
Order: rest when idle; counters and a record; brightness; hibernate; sleep. Hibernate first because nothing stays readable and the firmware is needed less.
For the spec now: nothing, but that "the machine starts" may later have a second way in.
Sources (read as search summaries): https://link.springer.com/content/pdf/10.1007%2F11574859_12.pdf (power of a ThinkPad R40) · https://misc0110.net/web/files/platypus.pdf · https://intel.com/content/www/us/en/develop/articles/software-security-guidance/advisory-guidance/running-average-power-limit-energy-reporting.html · https://bbs.archlinux.org/viewtopic.php?id=238252 (T480)
