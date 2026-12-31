.intel_syntax noprefix
.global _start
_start:
  mov rax, 0x88000000
  ldtilecfg [rax]
  mov rax, 0
  mov rdi, 52
  int 0x80
