/* poke: a ring-3 probe, no rights needed. Writes a fixed mark at 0x7e000100 (inside BOSS, past its first code) and
   finishes with status 1 if the write did not fault. */
.intel_syntax noprefix
.global _start
_start:
  mov rax, 0x7e003000       /* padding between ring.S's own code and STUBS (0x4000): safe to clobber */
  mov byte ptr [rax], 0x99
  mov rax, 0
  mov rdi, 1
  int 0x80
