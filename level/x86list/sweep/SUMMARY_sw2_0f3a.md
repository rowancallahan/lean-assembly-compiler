<!-- SPDX-License-Identifier: GPL-2.0-only -->
# 0F3A map, no prefix, redone per the coordinator's fix

256 opcodes x 16 = **4096 executed**, disk unchanged every batch. Almost entirely #UD with no
prefix (**4064 candidates, 254 opcodes**, no group-opcode exceptions this time — this map holds
nothing but imm8-taking SSE4/AVX forms, all prefix-gated). 32 candidates ran clean. As expected;
no finding. All four maps now done unprefixed: 1-byte, 0F, 0F38, 0F3A. Next: the prefix passes
(66/F2/F3/REX.W/F3+REX.W) across all four, which is where most of 0F38/0F3A actually comes alive.
