.intel_syntax noprefix
.global _start
_start:
  enclu
  mov rax, 0
  mov rdi, 84
  int 0x80
