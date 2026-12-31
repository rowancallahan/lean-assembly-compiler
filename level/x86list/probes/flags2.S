.intel_syntax noprefix
.global _start
_start:
  std                      /* DF=1: not auto-cleared by a trap */
  push 0x40202              /* AC(18)=1, IF(9)=1, reserved(1)=1 */
  popfq                     /* AC and DF are not IOPL-checked: CPL3 can set them this way */
  mov rax, 0
  mov rdi, 43
  int 0x80
