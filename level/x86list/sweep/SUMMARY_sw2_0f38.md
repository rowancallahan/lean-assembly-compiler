<!-- SPDX-License-Identifier: GPL-2.0-only -->
# 0F38 map, no prefix, redone per the coordinator's fix

256 opcodes x 16 variants = **4096 executed**, disk unchanged every batch. This map is almost
entirely SSSE3/SSE4/AVX forms that need a 66/F2/F3 prefix to mean anything; with no prefix:
**3744 #UD candidates over 235 opcodes** (230 fully #UD regardless of `/reg`, agreeing with
objdump; 5 more — `f0`,`f1`,`f6`,`f9`,`fc` — are #UD here but become real instructions
(`movbe`/`crc32`/`adcx`/`adox`-shaped) once the right prefix is added, due next). 352 candidates
ran clean. No crash, no forbidden access, nothing surprising — expected for an unprefixed pass
over a map built almost entirely around prefixes. Next: 0F3A (same expectation), then every map
again with 66/F2/F3/REX.W/F3+REX.W.
