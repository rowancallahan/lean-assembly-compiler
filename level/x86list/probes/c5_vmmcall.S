.intel_syntax noprefix
.global _start
_start:
  vmmcall
  mov rax, 0
  mov rdi, 86
  int 0x80
