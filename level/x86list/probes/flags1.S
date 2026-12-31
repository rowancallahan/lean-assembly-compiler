.intel_syntax noprefix
.global _start
_start:
  std
  stac
  mov rax, 0
  mov rdi, 42
  int 0x80
