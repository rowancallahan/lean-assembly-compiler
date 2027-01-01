.intel_syntax noprefix
xor r12d, r12d
xor ecx, ecx
1:
lar eax, cx
setz r13b
movzx r13d, r13b
shl r13d, 16
or eax, r13d
rol r12d, 1
xor r12d, eax
inc cx
jnz 1b
mov edi, r12d
