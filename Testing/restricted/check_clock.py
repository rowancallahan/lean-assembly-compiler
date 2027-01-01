# Two facts about the linked image that the clock argument in README.md rests on. Not a Lean proof.
import re
text = open('Restricted/KernelImage.lean').read()
text = text[text.index('def kernelText'):text.index('def kernelData')]
words = [int(w, 16) for w in re.findall(r'0x([0-9a-f]{8})#32', text)]
assert len(words) > 1000
# CSRs that show the clock: cycle, time, mcycle, mip, sip, stimecmp
clock = {0xC00, 0xC01, 0xB00, 0x344, 0x144, 0x14D}
csr = [(k, w >> 20) for k, w in enumerate(words) if w & 0x7f == 0x73 and (w >> 12) & 7]
assert csr and not [(k, c) for k, c in csr if c in clock]
# CLINT addresses are made by `lui rd, 0x2000 / 0x200c / 0x2004`: list every one
lui = [(k, w >> 12) for k, w in enumerate(words) if w & 0x7f == 0x37 and 0x2000 <= w >> 12 < 0x2010]
assert [v for _, v in lui] == [0x200c, 0x2004], lui
k = lui[0][0]
assert words[k + 1] >> 20 == 0xff8 and words[k + 1] & 0x7f == 3      # ld _, -8(_): mtime
assert sum(1 for w in words[k + 1:lui[1][0]] if w & 0x7f == 3) == 1
print('check_clock: ok; one load from mtime, at word', k + 1)
