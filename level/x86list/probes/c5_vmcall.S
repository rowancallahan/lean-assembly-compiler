.intel_syntax noprefix
.global _start
_start:
  vmcall
  mov rax, 0
  mov rdi, 81
  int 0x80
