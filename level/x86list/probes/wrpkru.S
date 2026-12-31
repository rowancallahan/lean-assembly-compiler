.intel_syntax noprefix
.global _start
_start:
  xor eax, eax
  xor ecx, ecx
  xor edx, edx
  wrpkru
  mov rax, 0
  mov rdi, 50
  int 0x80
