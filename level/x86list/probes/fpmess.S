.intel_syntax noprefix
.global _start
_start:
  sub rsp, 16
  mov dword ptr [rsp], 0x0000007e   /* MXCSR: unmask all, round-up, FTZ, DAZ, exception bits pending */
  ldmxcsr [rsp]
  fldcw [rsp+4]                      /* garbage control word is fine: only low 16 bits used; set below properly */
  mov word ptr [rsp+4], 0x033e       /* x87 control word: unmask all exceptions */
  fldcw [rsp+4]
  fldz
  fld1
  fdiv  st(0), st(1)                  /* 1/0: pending x87 exception, unmasked -> should raise #MF at the next wait/fp instr or trap */
  mov rax, 0
  mov rdi, 60
  int 0x80
