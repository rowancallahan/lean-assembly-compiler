/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only */
/* Where things lie. The tables in adapter.S say what each part is for EL0 and EL1. */
OUTPUT_ARCH(aarch64)
ENTRY(_start)
SECTIONS {
  . = 0x80000000;                  /* 2 MiB block: EL1 reads and executes */
  .text : { *(.text.start) *(.text*) *(.rodata*) }
  ASSERT(. <= 0x80200000, "code and programs too large")
  . = 0x80200000;                  /* 2 MiB block: EL1 reads and writes */
  .data : { *(.data*) }
  .bss (NOLOAD) : { *(.bss*) }
  ASSERT(. <= 0x80400000, "data too large")
}
/* Not in the file: the program's window, 64 KiB at 0x80400000; nano's work area, 0x81000000..0x82000000. */
