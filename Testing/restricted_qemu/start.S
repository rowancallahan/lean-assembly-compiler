.section .text.init
.globl _start
_start: la sp, stacktop
 call main
1: j 1b
.option norvc
.macro prog n
.balign 4
.globl p_\n
p_\n:
.endm
.section .rodata
prog ecall
 addi x5,x0,77
 mv x31,x5
 ecall
prog store
 li x6, 0x80001000
 sd x0,0(x6)
 ecall
prog load
 li x6, 0x80001000
 ld x7,0(x6)
 ecall
prog jump
 li x6, 0x80001000
 jr x6
prog csr
 csrw pmpcfg0, x0
prog csrs
 csrr x5, mscratch
prog mret
 mret
prog time
 rdtime x5
prog edge
 li x6, 0x8001fffc
 ld x5,0(x6)
prog clint
 li x6, 0x2004000
 li x7,-1
 sd x7,0(x6)
prog inwin
 li x6, 0x80011000
 li x7, 1234
 sd x7,0(x6)
 ld x8,0(x6)
 ecall
prog loop
1: addi x9,x9,1
 j 1b
.option rvc
prog cloop
c.nop
1: c.addi x9,1
 c.addi x9,1
 c.addi x9,1
 c.j 1b
.option norvc
.balign 4
.globl p_end
p_end:
.bss
.balign 16
.space 8192
stacktop:
