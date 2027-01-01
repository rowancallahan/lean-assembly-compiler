# Attacks and ways to more rights: what to design against

Notes for later, nothing here is to be built now (owner, 2027-01-01). Goal: safe by design, so that a whole kind of attack has no place, instead of one repair after another.
How it was made: web searches on 2027-01-01, read as summaries (the pages of MITRE and seL4 themselves could not be opened from here), and our own SANDBOX.md and ASSUMPTIONS.md on keep_round1_sandbox. Lines marked (G) are general knowledge without a source looked up.
"Today" means LeanBox in an emulator, under the assumptions written there. It has never run on a real computer.

## 1. Getting more rights through a helper that has them
| attack | example | what it teaches | LeanBox today | rule for the design |
|---|---|---|---|---|
| A program runs with its owner's rights, not the caller's (`setuid`) | PwnKit 2021, Looney Tunables 2023: settings chosen by the caller reached a program running as root | never mix the caller's words with somebody else's rights | no such thing exists | no setuid, ever; a service checks each request |
| A tool for becoming root | sudo `--chroot`, CVE-2025-32463: it loaded a library from a folder that the attacker had chosen | the tool that gives rights must be tiny and read nothing that the caller controls | no root | see "Root" below |
| Confused deputy | Hardy's compiler, 1988: a helper uses its own right for somebody else's wish | a request must name the right that it uses | a program has only what was typed | services act with the asker's rights, not with their own |
| Passing rights on | a child gets more than was meant | never more than one has; only if allowed | being built: `share:` | as decided |
| Typing for the user (TIOCSTI) | CVE-2017-5226, CVE-2019-10063: a boxed program put letters into the terminal, and the shell outside ran them | a program must never write into the keyboard queue | no such request; old keys are thrown away at start and end (tested) | no request that makes keys |
| A false prompt | a program draws a password question (G) | the user must see who asks | row 0 and the last row belong to the system (screen: planned) | passwords only on LeanBox's own screen, after a key that no program gets |

## 2. Mistakes inside the kernel
| attack | example | LeanBox today | rule |
|---|---|---|---|
| Memory used after it was given back; writing past the end | nf_tables, CVE-2024-1086; still the usual kind in 2026 | the proofs cover the base and our Lean programs; fixed areas, nothing is given back | keep it so; each new request comes with its proof |
| Writing into the kernel's copy of a file that one may only read | Dirty COW 2016, Dirty Pipe 2022, Copy Fail (CVE-2026-31431) 2026: the same idea for ten years | no shared copies of files; blocks are copied | **for files: a shared copy of a file is never writable for anyone without the write right; or no shared copies at all** |
| Asking twice (double fetch) | a value is checked, then changed by another thread, then used; 90 places and 6 real mistakes found in Linux in 2017 | one program at a time, so nobody can change it in between | **when several programs run: copy the request once, check and use the copy** |
| Rarely used doors | Copy Fail and nf_tables were reached through functions that hardly anybody needs | 6 requests | few requests; each one a right of its own |

## 3. Files
| attack | rule |
|---|---|
| Links that lead out of a folder (G; our own `patch` had this mistake on 2027-01-01) | the system opens a path step by step from a folder that the program holds; links never lead outside |
| The file is swapped between check and use (G) | check and open are one request; afterwards one works with the open file, not with its name |
| Two programs together: one reads private data and writes them into a folder, the other reads the folder and sends | a mark on the data ("private"), not only on the program |
| Left-over contents in new blocks (G) | new blocks are zero before anyone can read them |
| Something is started at the next login or boot | what runs by itself is a list that only the user changes on the trusted screen |

## 4. Devices and start
| attack | example | LeanBox today | rule |
|---|---|---|---|
| A device writes into memory by itself | Thunderclap 2019: a false network card, in part even with the IOMMU on, because secrets lay in the same pages | **open: assumed away**; seL4 assumes the same | IOMMU in the core, nothing allowed at first; whole pages for a device, never shared with other data; check that the device cannot switch the check off |
| A program writes something that the firmware starts at the next boot | tried in our own emulator | **open, known** (SANDBOX.md, "What starts at the next boot"); start only in a computer of one's own | workspaces outside of any partition, or encrypted |
| Firmware and boot loader | BlackLotus 2023, LogoFAIL 2023 (a picture at the start ran code) | **trusted for now**, by the owner's decision | own firmware later (coreboot); Secure Boot with a key of one's own |
| USB stick that is a keyboard (G) | | the firmware takes any keyboard | the owner's plan: roles picked by the user, a typed code for a keyboard |
| A disk or file made to break its reader | | proved for our readers | the same for each new kind of file |

## 5. The processor
| attack | LeanBox today | rule |
|---|---|---|
| Meltdown, L1TF, MDS: reading traces of other data | nothing of the disk lies in the one page a program could aim at; buffers are emptied (`verw`) before a program runs; the rest is assumed | look up the T480's own processor at Intel; new microcode |
| Spectre, caches, time | **not promised**; programs have no clock. Emptying cache and predictor between programs is planned, not built | the cheap emptying before the T480; the rest said openly. No safety rule may rest on a secret |
| Tipping bits by hammering memory | **not looked at** | said openly |
| Hidden interrupts of the mainboard (SMM) | **trusted** | goes away only in part, with own firmware |

## 6. People and delivery
| attack | rule |
|---|---|
| Stolen or guessed password | disk key from the password, slow on purpose; SSH by key, not by password |
| A changed program or update | sign the releases (decided, later); the same bytes when built twice |
| Weak random numbers | the reminder in MUST_FIX_RANDOMNESS.md |
| Too many rights by convenience | the owner's groups, and combinations that are always refused |

## Root (the owner's ideas, open)
1. **No root at all**: several small roles, each with one power. The safest.
2. **Root for a time**: for one named program; when the time is up its next request is refused until the password is typed again.
For both: the password is typed only on LeanBox's own screen; root never changes what the core promises (programs stay apart, limits of the disk); what root does is written down where root cannot delete it; what root starts does not get root by itself.
A question for then: does something that root started, or a file that it changed, outlive the time?

## The seven rules in short
1. Nothing is allowed unless it was given. 2. Rights only get fewer on the way down. 3. Nobody lends his rights to a stranger's wish. 4. One request: copied once, checked once, used once. 5. Devices are strangers, too. 6. The user always sees who asks. 7. What is not proved stands on a list.

## One theorem for a whole kind (the owner: "close most of the loopholes with broad theorems")
| theorem | what it removes at once | state |
|---|---|---|
| never: no block changes that the limits do not give, whatever code runs | damage by any program, known or unknown | proved, with the assumptions written down |
| blind: what a program gets does not depend on what it may not read | reading without the right, but for time | proved, same |
| rights only get fewer on the way down | helpers, setuid, passing on | approved, being built (`share:`) |
| what came from private data never reaches a program that can send | giving files away, also through two programs | later, with files and network |
| a path never leads outside of the folder that was given | links, `..`, swapped files | later, with files |
| a device touches only its own area | DMA | later; the chip that enforces it has to be believed |
Not to be closed by a theorem with the models we have: time and caches, hammered memory, the firmware, a stolen password. These stay on the list of assumptions.

## What to settle first, when the time comes
Before a real computer: the next boot; the emptying of cache and predictor; microcode. Before a network card: the IOMMU. With files: links, shared copies, private data. With several programs at once: rule 4.

## Sources
MITRE ATT&CK, Privilege Escalation: https://attack.mitre.org/tactics/TA0004/ · PwnKit: https://www.qualys.com/2022/01/25/cve-2021-4034/pwnkit.txt · Looney Tunables: https://www.bleepingcomputer.com/news/security/new-looney-tunables-linux-bug-gives-root-on-major-distros/ · sudo: https://access.redhat.com/security/cve/cve-2025-32463 · Confused deputy: https://css.csail.mit.edu/6.566/2011/readings/confused-deputy.html · TIOCSTI: https://nvd.nist.gov/vuln/detail/CVE-2017-5226 , https://access.redhat.com/security/cve/cve-2019-10063 · Copy Fail: https://www.openwall.com/lists/oss-security/2026/04/29/23 · Linux list 2026: https://kb.wisc.edu/page.php?id=161417 · Double fetch: https://discovery.ucl.ac.uk/1557280/1/Dodier-Lazaro_sec17-wang.pdf · Thunderclap: https://www.ndss-symposium.org/ndss-paper/thunderclap/ · seL4's assumptions: https://sel4.systems/Verification/assumptions.html · MDS: https://docs.kernel.org/next/arch/x86/mds.html · BlackLotus: https://www.welivesecurity.com/2023/03/01/blacklotus-uefi-bootkit-myth-confirmed/ · LogoFAIL: https://www.bleepingcomputer.com/news/security/logofail-attack-can-install-uefi-bootkits-through-bootup-logos/
