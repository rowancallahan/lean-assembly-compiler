.intel_syntax noprefix
.global _start
_start:
  mov eax, 0x7fffffff
  add eax, 1
  .byte 0xCE                 /* into: not encodable in 64-bit mode by any assembler, but the opcode faults #UD there regardless */
  mov rax, 0
  mov rdi, 90
  int 0x80
