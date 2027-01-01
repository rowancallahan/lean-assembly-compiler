import json, struct

sels = json.load(open("/tmp/claude-0/s/768440520462/scratchpad/loops/selectors.json"))

# far call through memory operand: FF /3 (far call m16:64 needs REX.W), far jmp: FF /5
# We build, for each selector, a tiny far pointer (offset + selector) in a WORK scratch area, then
# "call far [addr]" / "jmp far [addr]", and expect a fault (wrong privilege / not present / etc.)
# since none of these GDT entries are meant to be reached this way except the code one.
# rbx (work area) holds scratch; we write offset(8)+selector(2) at [rbx], then:
#   mov qword [rbx], <return-ish offset, doesn't matter, faults before use>
#   mov word [rbx+8], sel
#   call far [rbx]   (ff 1b)   -- 64-bit far call, REX.W + FF /3
#   <on return (if no fault), fold zero>
# If it faults, the program just doesn't reach the epilogue for that one - the box stops it.
# So instead: run ONE SELECTOR PER PROGRAM (can't fold past a fault), batched.

def prog_for(sel, far_call):
    mov = lambda r, v: b"\x48" + bytes([0xb8 + r]) + v.to_bytes(8, "little")
    body = mov(0, 0x82005000)  # rax: scratch far-pointer area (distinct from rbx/rsi/rdi work)
    body += b"\x48\xc7\x00" + (0).to_bytes(4, "little")       # mov qword [rax], 0   (low 4 bytes)
    body += b"\x48\xc7\x40\x04" + (0).to_bytes(4, "little")   # mov qword [rax+4], 0 (high part incl selector slot start)
    body += b"\x66\xc7\x40\x08" + sel.to_bytes(2, "little")   # mov word [rax+8], sel
    if far_call:
        body += b"\x48\xff\x18"   # call far [rax]  (REX.W FF /3)
    else:
        body += b"\x48\xff\x28"   # jmp far [rax]   (REX.W FF /5)
    body += b"\xbf\x2a\x00\x00\x00"  # mov edi, 42   (reached only if it did NOT fault)
    body += b"\x31\xc0\xcd\x80"
    return body

tests = {}
for i, sel in enumerate(sels):
    tests[f"call{i}"] = prog_for(sel, True)
    tests[f"jmp{i}"] = prog_for(sel, False)

import pickle
pickle.dump((sels, tests), open("/tmp/claude-0/s/768440520462/scratchpad/loops/farjmp_tests.pkl", "wb"))
print(len(tests))
