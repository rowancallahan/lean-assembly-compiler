# Programs for LeanBox: the order, and the viewer

The owner's order of 2027-01-01. C programs are compiled unchanged through our musl layer wherever that works.

1. `vi`: keys, waiting, screen (approved, being built)
2. `ping`, then `wget` and `curl` without encryption; Lua beside it, as a test of interpreters
3. **Files** with folders and rights. The owner decides: file system, rights per folder or file, what survives a power cut
4. A right to draw **pixels** (proposed: `screen:` with pixels, the system keeps its edge)
5. TeX (plain first, then LaTeX) and Python (reading and writing files is enough at first)
6. Git
7. NumPy, built into Python; loading code while a program runs comes later, if at all

`https` and SSH: the encryption from pyca/verified-garbage (proved assembly, used under BSD), the TLS talk from a small C library (mbedTLS), not proved.

## The viewer: one app, written by us
One program for SVG (lean-svg), PNG, JPEG, and PDF with basic fonts.

**Shape.** One small list of drawing orders in the middle: fill a path, place a picture, clip, move and scale. Each format is a reader, from bytes to that list; one painter makes pixels of it. A new format is then a new reader, and the painter is proved once. TeX's own output (DVI) is one more reader.

| step | needs | promise |
|---|---|---|
| PNG | inflate, the filters | the pixels are those of the standard |
| painter + SVG | paths, curves, edges; nano needs arrays | the painter does what the list says |
| letters | outlines of TrueType and Type 1 | a letter is the path in the font file |
| DVI | letters | each letter at the place the file gives |
| JPEG, the common kind | Huffman, cosine transform | within the rounding that the standard allows |
| PDF, a small part | all above, the file's table of objects, inflate | at first none: text about where it belongs, simple pictures. What is skipped is named in one line |

**PDF: what "small" means.** Pages with text in built-in fonts, lines, filled shapes, PNG-like and JPEG pictures. Not: forms, scripts, signatures, encryption, transparency, missing fonts. Test: all pages that our own TeX makes, then a collection of real files, with the share that opens.

**Safety.** A reader runs in the box and gets the one file to read and the picture to draw, nothing else.

**First version (the owner, 2027-01-01):** PNG and JPEG are read by `stb_image` (C, public domain or MIT), in the box. The Lean readers replace it one by one, and it stays as the program to compare with. PDF likewise in plain C at first, as soon as possible, to look at the pages TeX makes: most other files may look bad (the owner). Branch keep_round1_viewer.

Open: the sentence of the right to draw pixels.

## Later: LeanBox on a website, to try out (the owner, 2027-01-01)
An emulator of the whole computer, compiled to WebAssembly, runs LeanBox's machine code unchanged. It is a demonstration: the emulator is not proved. What there is:
* branch keep_round1_webdesk: the window manager demo as a web page already (nano's RISC-V code in a small interpreter);
* qemu-wasm (ktock): QEMU in the browser, with demos for x86-64, ARM64 and RISC-V; whether it starts UEFI firmware, which the x86 LeanBox needs, is open;
* the RISC-V LeanBox needs no firmware, but starts in QEMU only with the change of `misa`.
Nothing goes public without the owner's yes.
