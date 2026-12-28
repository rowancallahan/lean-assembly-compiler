# Programs for the box. test.py cuts this file at the lines "#= NAME WORDS: what must be on the screen" (several lines for one program are several runs) and puts the first part before each.
# rdi input, rsi its length, rdx work, r8 output, rax and rsp the end of work, r15 the way out
.intel_syntax noprefix
.macro finish status, length
  mov edi, \status
  mov rsi, \length
  int 0x80
.endm
.macro read10 where            # rax = the hexadecimal number at \where, up to a zero byte
  xor eax, eax
8: movzx ecx, byte ptr [\where]
  inc \where
  jrcxz 9f
  shl rax, 4
  mov ebx, ecx
  and ebx, 15
  shr ecx, 6
  lea ecx, [rcx + 8 * rcx]
  add ecx, ebx
  add rax, rcx
  jmp 8b
9:
.endm
#= copy < a.txt: *a.txt
  mov rcx, rsi
  mov rbx, rsi
  mov rsi, rdi
  mov rdi, r8
  rep movsb
  mov rsi, rbx
  xor edi, edi
  jmp r15
#= status: [status 7]
  finish 7, 0
#= touch r81000000: ok
#= touch r811fffff: ok
#= touch r81200000: read
#= touch r80ffffff: read
#= touch w82000000: ok
#= touch w82ffffff: ok
#= touch w83000000: write
#= touch w81ffffff: write
#= touch w87ffffff: write
#= touch w88000000: ok
#= touch w8bffffff: ok
#= touch w8c000000: write
#= touch r8c000000: read
#= touch r801fffff: ok
#= touch w80000000: write
#= touch w801ffff0: write
#= touch r7fffffff: read
#= touch w81000000: write
#= touch w811fffff: write
#= touch x81000001: jump
#= touch x82000000: jump
#= touch x88000000: jump
#= touch x80200000: jump
#= touch r0: read
#= touch w0: write
#= touch x0: jump
#= touch rfee00020: read
#= touch wfee00380: write
#= touch rBOSS: read
#= touch wBOSS: write
#= touch xBOSS: jump
#= touch rBOSS+8000: read
#= touch wBOSS+9000: write
#= touch wBOSS+10000: write
#= touch wBOSS+12000: write
#= touch rBOSS+20ff8: read
#= touch r180000000: read
#= touch r7fffffffffff: read
#= touch rffff800000000000: read
#= touch wffffffffffffffff: write
#= touch r800000000000: read
#= touch wdeadbeefdeadbeef: write
  lea rbp, [rdi + 1]           # words: r, w or x and an address. The last two are no addresses at all: a processor says "forbidden", QEMU 8.2 a page fault
  movzx r10d, byte ptr [rdi]
  read10 rbp
  mov dword ptr [r8], 0x0a6b6f # "ok\n"
  cmp r10d, 'x'
  je 1f
  cmp r10d, 'w'
  je 2f
  mov cl, [rax]
  finish 0, 3
2: mov byte ptr [rax], 0
  mov dword ptr [r8], 0x0a6b6f
  finish 0, 3
1: jmp rax
#= mycode: jump
  mov word ptr [r8], 0x80cd    # int 0x80, written by the program itself
  xor edi, edi
  xor esi, esi
  jmp r8
#= in: forbidden
  in al, 0x60
  finish 0, 0
#= out: forbidden
  mov al, 0xfe
  out 0x64, al                 # would start the machine again
  finish 0, 0
#= cli: forbidden
  cli
  finish 0, 0
#= iopl: forbidden
  pushfq
  or qword ptr [rsp], 0x3000   # asks for the right to use ports: popf does not give it
  popfq
  cli
  finish 0, 0
#= hlt: forbidden
  hlt
  finish 0, 0
#= cr3: forbidden
  mov cr3, rax
  finish 0, 0
#= readcr3: forbidden
  mov rax, cr3
  finish 0, 0
#= wrmsr: forbidden
  mov ecx, 0xc0000080
  xor eax, eax
  xor edx, edx
  wrmsr
  finish 0, 0
#= lidt: forbidden
  lidt [r8]
  finish 0, 0
#= sgdt: forbidden
  sgdt [r8]
  finish 0, 0
#= xsetbv: forbidden
  xor ecx, ecx
  mov eax, 1
  xor edx, edx
  xsetbv
  finish 0, 0
#= clock: forbidden
  rdtsc
  finish 0, 0
#= int32: forbidden
  int 32                       # as if time were over
  finish 0, 0
#= int3: forbidden
  int3
  finish 0, 0
#= ring0: read
  push 8                       # the supervisor's code segment. A processor says "forbidden"; QEMU 8.2 reads this stack as if it were ring 0 and meets SMAP
  lea rax, [rip + 1f]
  push rax
  retfq
1: finish 0, 0
#= syscall: unknown
  syscall
  finish 0, 0
#= sysenter: unknown
  sysenter
  finish 0, 0
#= ud2: unknown
  ud2
#= div: division
  xor ecx, ecx
  div ecx
#= trace: other
  pushfq
  or qword ptr [rsp], 0x100    # a trap after each instruction
  popfq
  nop
  finish 0, 0
#= loop: time
  jmp .
#= halfint: time
  xor esp, esp                 # no stack at all, and the timer comes
  jmp .
#= deep: write
1: push rax
  jmp 1b
#= nostack: ok
  xor esp, esp
  mov dword ptr [r8], 0x0a6b6f
  finish 0, 3
#= toolong: length
  finish 0, 15728641
#= minus: length
  finish 0, -1
#= wrap: length
  mov rsi, 0x100000000
  xor edi, edi
  int 0x80
#= bigstat: length
  finish 256, 0
#= round: ok
  mov dword ptr [r8], 0x7f80   # rounds towards zero, and x87 with 24 bits; the next tool divides
  ldmxcsr [r8]
  mov dword ptr [r8], 0x0c3f
  fldcw [r8]
  std
  mov dword ptr [r8], 0x0a6b6f
  finish 0, 3
#= mark: marked
  mov rax, 0x5a5a5a5a5a5a5a5a  # everywhere
  mov rdi, 0x88000000
  mov ecx, 0x4000000 / 8
  rep stosq
  mov rdi, r8
  mov ecx, 0x1000000 / 8
  rep stosq
  vmovdqu ymm0, [r8]
  .irp n, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
  vmovdqa ymm\n, ymm0
  .endr
  .rept 8
  fld1
  .endr
  mov rcx, 0x0a64656b72616d    # "marked\n"
  mov [r8], rcx
  .irp r, rbx, rcx, rdx, rbp, r9, r10, r11, r12, r13, r14
  mov \r, rax
  .endr
  finish 0, 7
#= look a: clean
  mov rax, rbx                 # is there anything of the program before? the general registers
  .irp r, rcx, rbp, r9, r10, r11, r12, r13, r14
  or rax, \r
  .endr
  jnz 1f
  .irp n, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
  vorps ymm0, ymm0, ymm\n
  .endr
  vptest ymm0, ymm0
  jnz 1f
  .macro empty from, to        # is all memory from here to there 0?
  mov rdi, \from
  mov rcx, \to
  sub rcx, rdi
  xor eax, eax
  repe scasb
  jne 1f
  .endm
  empty 0x82000000, 0x83000000
  empty 0x88000000, 0x8c000000
  empty 0x81000002, 0x81200000
  lea rbx, [rip + 9f]
  empty rbx, 0x801ffff0
  fnstenv [r8]
  cmp word ptr [r8], 0x37f     # x87: as after a reset
  jne 1f
  cmp word ptr [r8 + 8], 0xffff
  jne 1f
  mov r10d, [r8 + 12]          # and the address of the last instruction
  or r10d, [r8 + 20]
  jnz 1f
  stmxcsr [r8]
  cmp dword ptr [r8], 0x1f80
  jne 1f
  mov rcx, 0x0a6e61656c63      # "clean\n"
  mov [r8], rcx
  finish 0, 6
1: finish 1, 0
9:
