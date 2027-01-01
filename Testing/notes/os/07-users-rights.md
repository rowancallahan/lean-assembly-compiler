# 7. Users and rights

Marks: **[R: where]** / **[M]**.

## What it is
Unix gives each process a user number and group numbers; each file has an owner, a group and mode bits; user 0 (root) passes all checks. LB instead gives a program a list of what it may touch.

## What programs rely on
* Real, effective and saved user and group ids; checks use the effective one. [R: credentials(7)]
* **setuid bit**: a program file that runs with its owner's id, not the caller's (`passwd`, `sudo`). [M]
* Linux splits root into "capabilities", per thread; `CAP_SYS_ADMIN` has become a catch-all. [R: capabilities(7); "catch-all": M]
* `id`, `chown`, `chmod`, and programs that check `getuid() == 0`. [M]

## Traps
* A setuid program inherits environment, descriptors, limits and working directory from an untrusted caller. Loaders ignore some variables for that reason. [R: 2024 XBD 8; M]
* Dropping privileges: groups first, then group id, then user id, and check that it worked. [M]
* **Ambient authority**: a program can do all its user can, also what the caller never meant (a "confused deputy"). [M]
* A permission is checked at `open`, not at each later read: changing the mode does not take away open descriptors. [M]
* Root in one place (file system, devices) is root everywhere. [M]

## LB today against this
| | Unix | LB |
|---|---|---|
| decides by | who you are | what you were given |
| given | at login, can change (setuid) | at start only, child's within parent's |
| object | files | disk block ranges, read and write apart |
| all-powerful | root | only the table of limits written on another computer [R: spec/Sandbox.lean] |
| revoke | partly | never needed: ends with the program |

The LB model is already a capability system, and its theorem is short (`Claim`). Users, setuid and modes would each enlarge it.

Gaps: block ranges do not name files (a file grows, moves); printing is not a right; there is no way to hand a program one new thing later, and no "start me something with more rights" (what `sudo` does).

## Smallest version to promise
Keep `Claim`: "a program changes only what it may write, learns only what it may read, and what it starts gets no more than it has." Extend "block" to "object".

## Owner decides
* Objects that rights name: blocks, files, directories (subtree), streams, clock, randomness (INDEX 2).
* May rights be passed between running processes (needs messages).
* How a person gets more rights: typed at the trusted prompt only (my view: yes, no setuid).
* What `id`, `getuid` answer to old programs (a fixed number).

## Can wait
Users, groups, passwords, capabilities in the Linux sense, access lists, revocation, audit logs.
