.intel_syntax noprefix
.global _start
_start:
  clzero
  mov rax, 0
  mov rdi, 87
  int 0x80
