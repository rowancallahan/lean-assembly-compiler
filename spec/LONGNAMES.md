<!-- SPDX-License-Identifier: GPL-2.0-only -->
# Long file names
**Built, as proposed; decided by the owner on 2026-12-30:** only the short name opens a file (A below), marks for everything outside ASCII, always shown. The definitions are in `Listing.lean` (`longOf`, `unitText`, `longText`, `tell`), the program is `nano/list.lean`.

**What a long name is:** text in entries of its own, called pieces, directly in front of the short one: up to 20 pieces of 13 characters (UTF-16), each with its number and a sum over the short name. Whoever writes the disk writes both names, and they need not have anything to do with each other. **A long name is a claim of the disk, no more.** That stays so whatever we check.

## What is shown

    1234 RENT20~1.TXT long 'Rent 2026.txt'
    88 PHOTO~1.EXE long 'photo\u202egpj.exe'
    dir OLD~1/ long 'old letters'
    7 NOTES~2.TXT long name damaged

1. The short name stands first: it is the one that opens, and `ls` shows if it is there twice.
2. The long one stands in quotes, so that spaces at its beginning and end can be seen. Letters, digits and signs of ASCII stand for themselves; **everything else, and `\`, `'` and `/`, is a mark with its number**: `\u00fc`. So two different long names never look the same, but for letters that the font makes alike, and none can end its quotes and go on as if it were ours. The price: `Müller.txt` is `M\u00fcller.txt`.
3. Only a complete name is shown: numbers without a gap down to 1, the first piece marked as the last of the name, the same sum in all, and it is the sum of the short name; 1 to 255 characters; behind the end only filling. Anything else is `long name damaged`, and the count of pieces that belong to nothing stays as it is.

## What a hostile disk can do with it

| attempt | what happens |
|---|---|
| pieces that do not belong: left over from another file, wrong order, a gap | `damaged`, or counted at the end. But the sum has only 8 bits: by accident a leftover fits once in 256 times, and on purpose always |
| two entries with one long name | both are shown, with different short names. Nothing says "twice": Windows takes `A` and `a` as the same, and for letters outside ASCII we would need its table for that |
| a long name that is the short name of another file: `EVIL.TXT long 'OK.TXT'` beside `OK.TXT` | both are shown. `cat OK.TXT` opens the second, because only short names open. This is the strongest reason for the rule below |
| letters that look like others, text from right to left, characters without width | marks |
| `l`, `1`, `I`; `O`, `0`; capital and small | shown as they are; the reader must look |
| text that looks like our lines: `x' 12 OK.TXT` | the quote is a mark; the row has the bar of an output |
| a program that Windows shows as `photo.jpg` | here one sees both names. That is what we would gain |
| very many long names | a piece of 32 bytes can become 78 bytes of text, so a full directory gives 2.5 MB. That is over nano's limit of 2.1 MB: so `list` counts what it writes and stops behind 900000 bytes, and `ls` says that it is too long: the disk hides itself, not another |

## What is typed to open one
**A, decided: the short name.** The long one is only for reading. `path`, `once`, `dir`, `fat` and their theorems stay as they are (`shown_opens`: what `ls` shows opens this entry or nothing).
**B, not built: also the long name, in quotes**, `cat 'Rent 2026.txt'`, if exactly one entry of the directory has it as its long *or* short name, letter for letter; else the message as for a name that is there twice. A new program would look for the short name first; `fat` stays. A name with a mark could still not be typed. B needs a second theorem as strong as `shown_opens`, and one name more that a disk can choose freely.

## What is proved, tested, not known
**Proved** (`proofs/LongName.lean`, `proofs/Entries.lean`, `proofs/Path.lean`):
1. The program writes what `Listing.lean` says, for every directory; of a text above 900000 bytes only a beginning that is above it too (`m_eq`), and then the screen says that it is too long.
2. From the shown text the 16-bit characters can be read back, and the closing quote cannot be in it (`read_back`).
3. Each listed entry has its line, and the pieces that this line speaks of stand directly in front of the entry and all have the sum of its short name (`tell_has`). A name is shown only if `longOf` calls the pieces complete.
4. The short name in the line opens this entry or nothing (`shown_opens`), as before.

**Tested:** `test/listing.py` with a second reader in Python; three of seven disks have directories full of long names, two of three of these names forged in one of 18 ways; also texts just below and above 900000 bytes. `test/faults.sh` plants 23 mistakes in `list`.

**Not known:** that Windows shows the same name. Systems differ in what they accept as complete.
