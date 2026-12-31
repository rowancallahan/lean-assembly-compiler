.intel_syntax noprefix
.global _start
_start:
  xor eax, eax
  mov ds, eax
  mov es, eax
  mov fs, eax
  mov gs, eax
  mov rax, 0
  mov rdi, 53
  int 0x80
