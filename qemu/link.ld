/* SPDX-License-Identifier: GPL-2.0-only */
ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text : { *(.text.start) *(.text*) }
  .rodata : { *(.rodata*) *(.srodata*) }
  .data : { *(.data*) *(.sdata*) }
  .bss : { . = ALIGN(8); bss_start = .; *(.sbss*) *(.bss*) *(COMMON) . = ALIGN(8); bss_end = .; }
  . = 0x80400000;
  .user : { KEEP(*(.user)) }
  . = 0x80500000;
  . = . + 0x100000; stack_end = .;
  heap_start = .;
  heap_end = 0x84000000;
  /DISCARD/ : { *(.eh_frame*) *(.comment) *(.note*) *(.riscv.attributes) }
}
