.intel_syntax noprefix
xor r12d, r12d
xor ecx, ecx
1:
verw cx
setz r13b
rol r12d, 1
movzx r13d, r13b
xor r12d, r13d
inc cx
jnz 1b
mov edi, r12d
