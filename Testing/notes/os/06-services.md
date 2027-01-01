# 6. Starting and services

Marks: **[R: where]** / **[M]**.

## What it is
The kernel starts one program, process 1. It prepares the system, starts the long-running programs (services), and stops everything at the end.

## Process 1 must
* Start everything else; collect dead orphans (topic 2). [R: wait(2)]
* Never exit: on Linux the kernel panics. [M]
* On Linux it receives only signals it handles. [R: pid_namespaces(7)]
* Shut down: stop services, unmount, flush disks, power off. [R: bootup(7)]

## The family
* **sysvinit**: numbered shell scripts run in order per "runlevel"; daemons put themselves in the background and write a PID file. [M; daemon(7) lists the steps] **OpenRC**: scripts with declared dependencies. [M]
* **runit**: three stages (set up, run, shut down); one supervisor per service directory restarts `./run` when it ends, waiting 1 s if it ended at once. [R: runit(8), runsv(8)] **s6**: the same idea, smaller parts. [M]
* **systemd**: declarative unit files; `Wants`/`Requires` (pull in) are separate from `Before`/`After` (order); parallel start, so order is not deterministic. [R: systemd.unit(5), bootup(7)] Also timers, logging (journal), device events (udev), login sessions (logind). [R: systemd.timer(5), udev(7), logind(8)]

## Traps
* Requiring is not ordering: without `After` both start at once. [R: systemd.unit(5)]
* "Started" is not "ready": a forked process may not listen yet. systemd has notify types for this. [R: systemd.service(5) Type=]
* Restart loops need a rate limit. [R: systemd.service(5); M for the defaults]
* PID files go stale and point at strangers (PID reuse). Supervisors that stay the parent avoid this. [M]
* Logs: a pipe from each service to a logger; decide size limit, what happens when full (block, drop, overwrite). [R: journald.conf(5) has such limits; M]
* Timers: wall clock jumps; machine off at the due time (`Persistent=` runs it later). [R: systemd.timer(5)] cron has no catch-up and a nearly empty environment. [M]
* Shutdown: ask (TERM), wait a fixed time, kill, then sync and unmount. Order is the start order reversed. [M]
* Devices appear late and in changing order; names must come from properties, not from discovery order. [R: udev(7)]
* Login: check who it is, open a session on a terminal, set `HOME`, `PATH`, and rights; kill or keep its processes at logout. [M]

## Do not copy (my view)
Process 1 that does many jobs (parsing, logging, devices, network, DNS, time, logins in one body of trusted code); many unit types and implicit default dependencies; rules that run arbitrary programs on device events; behaviour depending on generated units and drop-in override files.

## Smallest useful subset
A fixed list of (program, rights, restart limit), known at build or boot time. Start in list order, restart on exit up to n times, each service's output to a bounded log, shutdown in reverse order.

## Smallest version to promise
"Each service runs with exactly the rights in the table, and is started at most n+1 times." Needs several processes (topic 2); with one process at a time it is only: "at boot the listed programs run in order, each with its listed rights."

## Owner decides
* Is process 1 part of the proved kernel or an ordinary program with all rights (my view: ordinary program, small, proved later).
* Fixed list or dependencies (my view: fixed).

## Can wait
Timers, cron, udev (fixed drivers found at start), logins, mounting more than one disk, socket activation.
