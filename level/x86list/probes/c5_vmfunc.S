.intel_syntax noprefix
.global _start
_start:
  vmfunc
  mov rax, 0
  mov rdi, 82
  int 0x80
