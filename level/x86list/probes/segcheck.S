.intel_syntax noprefix
.global _start
_start:
  mov ax, ds
  mov rdi, rax
  mov rax, 0
  int 0x80
