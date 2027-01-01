/* Where things lie. The program's window is 64 KiB at 0x80400000. */
OUTPUT_ARCH(riscv)
ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text : { *(.text.start) *(.text*) *(.rodata*) *(.last) }
  . = 0x80100000;
  .data : { *(.data*) }
  .bss (NOLOAD) : { *(.bss*) }
  ASSERT(. <= 0x80400000, "system too large")
  .window 0x80400000 : { *(.window) }
  ASSERT(. <= 0x80410000, "program too large")
}
