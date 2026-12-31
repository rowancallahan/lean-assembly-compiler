.intel_syntax noprefix
.global _start
_start:
  push 0x40602              /* DF(10)=1, AC(18)=1 */
  popfq
  mov rax, 1                /* read */
  mov rdi, 0                /* block 0 */
  mov rsi, 0x82000000       /* into output */
  int 0x80
  mov rax, 3                /* print 12 bytes at output */
  mov rdi, 0x82000000
  mov rsi, 12
  int 0x80
  mov rax, 0
  mov rdi, 0
  int 0x80
