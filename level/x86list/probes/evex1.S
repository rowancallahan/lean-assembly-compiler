.intel_syntax noprefix
.global _start
_start:
  vpxord zmm0, zmm0, zmm0
  mov rax, 0
  mov rdi, 51
  int 0x80
