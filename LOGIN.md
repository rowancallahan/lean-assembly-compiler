<!-- SPDX-License-Identifier: GPL-2.0-only -->
# A log-on, and an encrypted disk
A plan. Of it only the cipher is built and proved (branch `keep_round1_aes`, `login/`). It is an example of how such a system is divided and proved; the cipher is the usual one, the way from password to key is not yet safe (see "What cannot be proved").

## The stick
| part | what is there | who can read it |
|---|---|---|
| blocks 0 and 1 | mark, partitions, limits, as today | everybody |
| partition 1, boot | `sandbox.efi`; at first also the programs (decision 1) | everybody |
| first block of partition 2: the **header** | a mark, 32 random bytes (salt), and 448 encrypted bytes: the disk key (64 random bytes), then 384 zeros | everybody, without use |
| the rest of partition 2 | each block encrypted by itself: AES-256 in XTS mode, number of the block as tweak | only who has the disk key |

`derive salt line` makes a key from what was typed. `accepts header line`: with it the 448 bytes decrypt so that the last 384 are zeros. The disk key is what stands before them. The password is stored nowhere, and changing it changes one block. Linux could open partition 2 with `cryptsetup` (plain, aes-xts-plain64) if it is given the disk key: a test that is not ours.

## The states
`inductive Login | Starting | Locked | Prompt (key) | Running (key) (rights) (programs) | Stopped`

| state | reads of the disk | writes | programs in ring 3 | leaves to |
|---|---|---|---|---|
| Starting | block 0 of each disk, block 1 of ours | nothing | none | Locked, Stopped |
| **Locked** | at Enter: blocks 0 and 1 again (is it still this stick?) and the header | nothing | none | Prompt, **only if `accepts`**; else Locked; Stopped |
| Prompt | at Enter: blocks 0, 1, the header, partition 1 | nothing | none | Running; Locked by `lock`; Stopped |
| Running | what the typed rights allow | what they allow, only in partition 2, only encrypted; at the end a flush | at most four, one inside the other | Prompt, Stopped |
| Stopped | nothing | nothing | none | nothing |

Each phase of `sys` belongs to exactly one state: a function `login : Sys.State → Login`, so the table is a theorem and not a picture. `lock` makes the disk key and all memory zero (`clean` does the second already). Letters of the password show as `*`.

**Where the key is.** At one place in the memory of the system, never in a cell that `sys` looks at. `sys` only orders: copy the key and a block to the new program `seal`, run it, copy the result. `seal` answers one byte (accepted or not) and moves bytes. So `sys` cannot decide anything by the key, and that is the core of theorem C. If a read fails, nothing is decrypted: the program gets zeros and the answer 2, as today.

## The theorems
**Two words.** A line is *accepted* if `accepts header line = true`. The *right password* is the one that the header was made with. The right password is always accepted (B, a theorem). That nothing else is accepted is no theorem: it is an assumption about AES, and the only difference between the two words. All theorems speak of *accepted*.

All on Kraken's model for the machine code of the base, with the assumptions of `SANDBOX.md`.
* **A, the gate.** In each run from the first instruction, whatever is typed and whatever the firmware answers: up to an Enter with a line and a header for which `accepts header line = true`, each read that the firmware is asked for is one of the table's lines Starting and Locked, no block is written, and no program runs in ring 3. After `lock` the same holds again.
* **B, the way in.** If the header was made with this line (`make salt line key`), `accepts` is true, and the key that comes out is `key`. For each password of 1 to 32 letters, none of them 0, each salt, each key. A longer line is refused, not cut: otherwise everything that begins with the right 32 letters would open the disk. It follows from the round trip of the cipher.
* **C, secrecy inside.** Two machines, with two keys, two passwords, two disks. In the blocks that the typed rights allow to read, the *decrypted* bytes are the same; all others may differ in any way. Then a running program gets the same bytes in both, at each step, for ever: it learns nothing about key, password, or a block outside of its rights, also not in encrypted form.
* **D, only encrypted.** Each block that is written is `encrypt key n p`, with `n` the number of the block and `p` 512 bytes that the program gave. And reading it back gives `p`. A power cut leaves each block old or new as before, so the promises of `FILES.md` stay: each block is encrypted by itself.
* Under them: the program `seal` computes the AES-256 of FIPS-197 and XTS of IEEE 1619 as we write them down in Lean; decrypting undoes encrypting. Tested against the examples in the standards, and `openssl`.

### What has to be believed beyond `SANDBOX.md`
| | what is believed | if it is wrong | what tests it |
|---|---|---|---|
| 11 | **The firmware answers the same whatever bytes lie in a block** that it reads or writes: its answers depend on which block is asked for, not on the content. Until now this was needed only for blocks that nobody reads | a program could learn something about the key, or about encrypted bytes | to come: `twin.py` with two keys |
| 12 | **AES behaves like a random choice** | another line than the right password is accepted; or the encryption hides nothing | nothing of ours |

## What cannot be proved
1. **That only the right password is accepted.** Another line could make the same 384 zeros. There are about 2^210 lines that one can type; if AES behaves like a random choice, the chance that any of them fits is below 2^-300 (with the usual 16 bytes in place of 384, about 2^82 others would fit). "Behaves like a random choice" is believed, for all of cryptography; nobody has a proof.
2. **That the encryption hides anything.** Believed since 2001, not proved. The theorems say that it is *this* cipher, and that it is used.
3. **That nobody guesses.** Short passwords protect nothing: `disk.py` warns below 12 letters, and makes no header for an empty password or one of more than 32 bytes. Who has the stick needs neither our screen nor our program: he tries passwords on his own computers. In the first, simple form (the letters, filled up with zeros, are the AES key) one processor core tries roughly ten million a second: eight random small letters last some hours. PBKDF2 with 600000 rounds makes that about a million times slower. The gate (A) protects only against somebody who sits at *our* running system.
4. **That the boot part is ours.** Somebody can take the stick, put in a `sandbox.efi` that writes down the password, and give it back. Only Secure Boot or a stick that one keeps helps.
5. **What the firmware keeps.** It sees each key that is pressed, and may keep it. We make our memory zero; its memory we do not. After switching off, memory can keep its content for seconds to minutes.
6. **Time.** Nothing is promised, as before. But a usual AES with tables tells a hostile program parts of the key through the cache, so ours has no tables: only `and`, `xor` and shifts, the same steps for each key.
7. **What XTS does not do.** Who sees the stick twice sees which 16 bytes changed; he can put back old blocks, or spoil 16 bytes, and nobody is told. Whether a stick is used, and how much, is visible.

## What changes in the code
* `base.lean` (asked of SANDBOX, not done): one more program. `names` gets `"seal"`; in `run`, `.cmpi 8 6` becomes 7; the two asserts with 6; in the proofs `Progs` gets a line for it, and `k < 6` becomes 7. No new record, nothing in `ring.S`.
* `sys.lean`: phases for the log-on, `lock`, and one more round for each block, before a write and after a read. The place of the key joins `Stays`, up to `lock`. `limits` also asks that each `w:` lies in partition 2 behind the header.
* The proofs that go through all phases must be done again for the new ones (`Rounds`, `Guarded`, `Blind`, `Kin`, `Starts`); C is new work: `Same` becomes "the same but for the key, and the places where encrypted bytes lie".

## Decisions for the owner
The first version is planned with these recommendations; you can change each of them.

| | question | recommendation |
|---|---|---|
| 1 | Where are the programs? | First on the boot part, as now: small change, but everybody can see and exchange them. Later in partition 2 |
| 2 | A random disk key in the header, or the password as the disk key? | In the header: the password can be changed without writing the whole disk again |
| 3 | From password to key | First simple, with a warning on the screen. Then PBKDF2; our SHA-256 (`sha256sum`) is proved already |
| 4 | May a program write outside of partition 2, to exchange files with other computers? | No. Then theorem D has no exception. Reading there: yes, if typed |
| 5 | A limit for wrong passwords? | No: switching off begins the count again, and it stops nobody who has the stick |
| 6 | Who makes the header? | `disk.py` on another computer, with its random numbers. Our system has no good source for them |
