.intel_syntax noprefix
.global _start
_start:
  rdpru
  mov rax, 0
  mov rdi, 90
  int 0x80
