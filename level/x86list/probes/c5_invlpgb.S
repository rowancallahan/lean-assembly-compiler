.intel_syntax noprefix
.global _start
_start:
  invlpgb
  mov rax, 0
  mov rdi, 91
  int 0x80
