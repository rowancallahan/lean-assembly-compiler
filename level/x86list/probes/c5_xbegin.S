.intel_syntax noprefix
.global _start
_start:
  xbegin 1f
1:
  mov rax, 0
  mov rdi, 85
  int 0x80
