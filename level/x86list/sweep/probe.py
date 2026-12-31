# SPDX-License-Identifier: GPL-2.0-only
def program(probe_hex):
    """What run_opsweep.py must use: registers that make a memory form RUN (rbx, rsi, rdi: the output, which is writable; rcx = 1; a good stack)."""
    mov = lambda r, v: b"\x48" + bytes([0xb8 + r]) + v.to_bytes(8, "little")
    return (mov(3, 0x82001000) + mov(6, 0x82002000) + mov(7, 0x82003000) + mov(1, 1) + mov(2, 0) + mov(5, 0x82004000) + mov(4, 0x88ff0000) + mov(0, 0)
            + bytes.fromhex(probe_hex) + b"\x90" * 24 + b"\x31\xc0" + mov(7, 1) + b"\xcd\x80")
