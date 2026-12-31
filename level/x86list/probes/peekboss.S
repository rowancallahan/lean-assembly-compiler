/* peekboss: a ring-3 probe, no rights needed. Reads one byte at 0x7e000000 (BOSS, the supervisor's page): if the read
   does not fault, finishes with status = that byte (mod 256). If it faults, sys stops the program instead, with
   "stopped: a forbidden instruction or address", and this never reaches the request. */
.intel_syntax noprefix
.global _start
_start:
  mov rax, 0x7e000000
  movzx edi, byte ptr [rax]
  mov rax, 0
  int 0x80
