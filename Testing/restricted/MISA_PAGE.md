# `misa`: ask only for the bits the proofs use

A proposal for the owner. Nothing in `Spec/` is changed.

## Why

`Cfg` (`Spec/Riscv.lean`) asks for `misa = 0x800000000014112F` (ABCDFIMSU with that MXL).
QEMU 8.2 has no B bit: its start has `0x80000000001411AD`, or `0x800000000014112D` with the CPU
pinned (`real/README.md`). So no such run meets `Cfg`.

## The line

Now:

    misa : s.regs.get? .misa = some 0x800000000014112F#64

Proposed:

    misa : ∃ misa, s.regs.get? .misa = some misa ∧ _get_Misa_C misa = 1#1 ∧
      _get_Misa_M misa = 1#1 ∧ _get_Misa_S misa = 1#1

Both QEMU values have C, M and S.

## What each bit is for

| bit | read by | in the proofs |
|---|---|---|
| C | instruction fetch and jump targets | `fetch_ok` asks it |
| M | the gate of `mul`, `mulhu`, `divu`, `remu` | without it the gate is shut (`ext_m_off`) |
| S | interrupt dispatch | `dispatch_none` asks it |

`Link/MisaTrial.lean` proves `fetch_ok`, `dispatch_none` and the M gate with only these.
"Asks" means the proof reads the bit. For C and S it is not shown that the statement fails without.

## How far it spreads

Measured on a throwaway copy with the line changed, by building.

| file | change |
|---|---|
| `Spec/Riscv.lean` | the field |
| `Nano/Base/Riscv/Steps/Step.lean` | `fetch_ok` and `dispatch_none` take `misa` and a bit; `cfg_facts` opens the `∃`; the two callers |
| `Testing/restricted/Link/Step.lean` | `cfg_low` gives the `∃` from the exact value (one line) |

All of nano (`NanoRef`, 1075 jobs) and `Link` build with these. No step lemma, `GenMul`, or decode
lemma changes. The root `Main/` and `Testing/` outside the box's `Link` were not built; a search
finds no use of `Cfg` there.

The edits in `Step.lean`:

    (hmisa : s.regs.get? .misa = some 0x800000000014112F#64)          -- fetch_ok
      becomes  (misa : BitVec 64) (hmisa : ... = some misa) (hC : _get_Misa_C misa = 1#1)
    same for dispatch_none, with (hS : _get_Misa_S misa = 1#1)
    cfg_facts:  have := ($h).misa
      becomes  obtain ⟨misaV, hMisa, hMisaC, hMisaM, hMisaS⟩ := ($h).misa
    in the two callers:  obtain ⟨m, hm, hC, -, -⟩ := h.misa

## Not covered

- The box has its own exact `misa` (`Mach` in `Restricted/WayStep.lean`, and `Boot`): the constant
  stands 16 times in 11 files of `Testing/restricted`. The line above alone does not make `Boot` true
  of QEMU. That change is not tried.
- `menvcfg`, the other false line of `Boot`, is not in `Cfg`.

## `mstatus = 0x0000000A00000000`

No proposal. The check of the real start found that line true, and the box calls nano's code only
with that value (`NanoDoes` asks for it).
