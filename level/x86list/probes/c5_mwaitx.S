.intel_syntax noprefix
.global _start
_start:
  mwaitx
  mov rax, 0
  mov rdi, 89
  int 0x80
