# How we respect other people's licences

The list of what we use, from whom and under which licence is in `NOTICE.md`; full texts are in `Testing/notes/licenses/`. This is a working note, not legal advice.

1. **Ideas are credited, code is marked.** A file that holds copied or ported code says so at its top: source repository, commit, holder, licence, and what we changed.
2. **The notice travels with every copy.** BSD, MIT and Apache allow copying if the copyright notice and the licence come along. That includes generated models, archives and binaries on other branches.
3. **GPL code stays out of this repository's Apache code.** seL4 (kernel, Haskell version, specification, most proofs) and most of Linux are GPL-2.0-only. A port of them is most likely a derived work: it gets the GPL, SPDX lines, credit per file, and a place of its own.
   * The seL4 experiment: branch `keep_round1_sel4-port`, no shared history or files with nano, never merged; to become its own repository.
   * Ported Linux drivers would go the same way.
   * Our own drivers (`keep_round1_drivers`) are written from public hardware documents, without looking at GPL sources for code or tables.
   * Compiling a GPL program with nano is fine; if nano's prelude ends up in the result, many read plain Apache-2.0 as incompatible with GPL-2.0-*only*. So the prelude is offered under `Apache-2.0 OR GPL-2.0-only` (owner's decision, 2026-12-30; list of files in `NOTICE.md`). The start code that the back ends write into every program is under both licences too (owner's decision, 2026-12-30): ten defs in `Nano/Codegen/Gen.lean` and two in `Nano/Codegen/GenArm.lean`, named in `NOTICE.md`.
4. **CompCert and clean** are not free for commercial use: we take ideas and never text.
5. **Processor models are never edited.** Generated copies name the source commit and the generator.
6. **Models and libraries without a licence** (now lean-sail: no licence file, one file says Apache-2.0) are not copied into our sources. To do: ask its authors.

## Checked on 2026-12-28
* Each licence in `NOTICE.md` was read in its source repository on this day.
* Missing until then: the BSD texts on our branches that hold generated Sail models (`keep_round1_deps-rv-regen434`, `-435`, `deps-rv-regen434`, `keep_round1_deps-armv9-partitioned`, `build-cache`). Added as an extra file; the models are unchanged.
* Missing until then in `NOTICE.md`: Kraken, sail-arm, lean-sail and the names of the licences.
* Not checked: old work branches, and whether each file with copied code has its mark.
