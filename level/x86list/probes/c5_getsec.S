.intel_syntax noprefix
.global _start
_start:
  getsec
  mov rax, 0
  mov rdi, 83
  int 0x80
