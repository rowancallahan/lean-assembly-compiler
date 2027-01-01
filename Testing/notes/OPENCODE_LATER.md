# OpenCode in LeanBox: a goal for much later
Owner, 2027-01-01: run OpenCode as a program in the box "and be able to set its permissions"; "it needs internet and a bunch of other ones". Nothing to build now.
OpenCode: an open coding agent (github.com/anomalyco/opencode), TypeScript, run by Bun; MIT (its LICENSE file looked at).

**What it needs, against what there is**
| need | today |
|---|---|
| network with TLS, the clock, good random numbers, root certificates | ping and curl run on Linux through our musl; no network in the box |
| files with folders; to watch a project folder | files in memory only; the owner designs files |
| start programs (git, a shell, search tools, compilers) and read what they print, several at once | one at a time; `share:` is being built; no pipes |
| a terminal: keys, colours, size | keys proved; screen next |
| a JavaScript runtime: Bun is large, uses threads and makes machine code while it runs | 1 MiB for a program, about 55 MiB of memory, no memory that is writable and then runs |
| several hundred MB of memory (guess, to be measured) | see above |
Bun can also compile ahead of time without making code at run time (1.5, December 2026): the way to look at first.

**Tried on 2027-01-01:** JavaScript itself runs in LeanBox (in QEMU): QuickJS, 815 KB, 89 of 89 scripts as on Linux, among them zod and diff from npm (libc/JS.md on keep_round1_musl). OpenCode 1.19.6 for Linux is one program of 216 MB with Bun inside: 200 times too large for the box today. The step between is our own small agent (below); JavaScript is one more thing that it may run.

**Steps.** 1. A small agent of our own, its harness in Lean: one model, read file, propose a change, run one allowed program. It needs little more than curl and files, and shows whether the rights are the right ones. 2. Git and a shell. 3. OpenCode itself, when processes, threads and memory are there.

**The small agent, the owner's sketch (2027-01-01, no rush): its harness is written in Lean** ("it would be super short") and compiled by nano: one function, the talk so far and the model's answer in, the next step out (a tool with its words, or the answer for the user, or "refused"). To prove: it only ever asks for tools on the list, with a path inside the folder given; a broken answer of the model gives "refused", never a step; it stops after the number of steps given. Around it: JSON (read and write, in Lean too), network and encryption (C at first). The protection is still the rights of the box, not this proof.
It talks to the Claude API; runs MicroPython for most things, and our commands (cat, ls, grep, later ash). One loop: send the talk, get back an answer or a wish to use a tool, run it, send the result. First tools: read a file, write a file, run a script, run a command. Needs: network with TLS, real files, starting programs one after the other (`share:`). Not needed for it: several programs at once, threads, pipes.

**First way, the owner's: the harness asks, not the system.** It shows the request, waits for the key, writes the record. Nothing of LeanBox changes. To prove in Lean: a tool that needs approval is never run without a yes to exactly this request. The harness has the rights from the start; a yes never gives more than these. What it starts gets neither `keys:` nor `screen:`, or a script could fake the question or the answer; and only the rights that this one step needs (`share:`). The record in a folder that only the harness may write.

**Asking for approval as a right of the system (owner, later, for any program):** `approval_request:` is a right of its own, off by default, because the rights are meant to be set at the start. With it a program may ask, for example, for one more file; the user or a manager says yes or no. And: requests for files can be recorded (audit).
- The question stands on the system's own row or screen, in the system's words: which program, which file, read or write. The program's own reason beside it, marked as its words.
- A yes is for this one thing, once or for a time. No answer is no. A limit on how often it may ask, so that nobody is worn down into saying yes.
- **Without touching "the rights of a program never change while it runs":** the program does not get the right; a manager program, which has it, does this one thing for it and hands over the result. Then the proved sentence stays, and only messages between programs are needed.
- The record: written by the system or the manager, only added to, out of reach of the program.

**The rights, the reason to do it here.** An agent reads text from strangers and can be talked into things, so its own questions ("may I run this?") are no protection. What LeanBox gives holds whatever the model says:
- read and write one project folder, nothing else; keys and passwords are never in reach
- network only to the address of the model, through the firewall process. Until there is one: everything it can read can leave the machine
- programs that it starts get the same rights or fewer, without network (`share:`)
- the key for the model stays with the firewall process, which adds it: the agent never sees it
- a limit on time and memory; a list of what it started and wrote; changes to a copy of the folder, which the user takes over or throws away
Good as a group of rights with a name ("agent").
Sources: https://github.com/anomalyco/opencode · https://bun.com/bun-aot-how
