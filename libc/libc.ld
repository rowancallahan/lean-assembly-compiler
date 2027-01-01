/* SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
   Code and constants stay where the system puts the file: at 0x80000000, read only. Variables go to the work memory at 0x88000000; their first values stand in the file behind the constants, and guest.c copies them. */
ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text : { KEEP(*(.start)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) *(.lrodata .lrodata.*) }
  . = ALIGN(64);
  data_from = .;
  .data 0x88000000 : AT(data_from) { data_to = .; *(.data .data.*) *(.got .got.plt) *(.ldata .ldata.*) . = ALIGN(8); __init_array_start = .; KEEP(*(.init_array .init_array.*)) __init_array_end = .; __fini_array_start = .; KEEP(*(.fini_array .fini_array.*)) __fini_array_end = .; . = ALIGN(8); }
  data_size = ABSOLUTE(SIZEOF(.data));
  file_end = data_from + SIZEOF(.data);
  .bss (NOLOAD) : { *(.bss .bss.*) *(COMMON) *(.lbss .lbss.*) }
  all_end = .;
  .others : { *(.ctors .tdata .tbss .tdata.* .tbss.*) }
  /DISCARD/ : { *(.eh_frame .eh_frame_hdr .comment .note .note.* .gcc_except_table .gcc_except_table.*) }
  ASSERT(SIZEOF(.others) == 0, "constructors and thread variables are not for the sandbox")
  ASSERT(file_end - 0x80000000 <= 0x100000, "the sandbox takes files of at most 1 MiB")
  ASSERT(all_end <= 0x8AB00000, "variables: at most 43 MiB, 1 MiB is for the stack")
}
