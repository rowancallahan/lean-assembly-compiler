.intel_syntax noprefix
.global _start
_start:
  monitorx
  mov rax, 0
  mov rdi, 88
  int 0x80
