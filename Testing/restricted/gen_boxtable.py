# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# Clock/BoxTable.lean from Restricted/BoxCode.lean and BoxDec.lean. Run in Testing/restricted.
import re
words=re.findall(r'0x[0-9a-f]{8}#32',open('Restricted/BoxCode.lean').read())
assert len(words)==136
src=open('Restricted/BoxDec.lean').read()
rows={w:' '.join(i.split()) for w,i in re.findall(r'^theorem dec_([0-9a-f]{8}) .*?ext_decode 0x\1#32 u = \.ok (.*?) u := by',src,re.M|re.S)}
ins=[rows[w[2:10]] for w in words]
out=['/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/',
'/- Written by gen_boxtable.py: the instruction at each of the 136 words of box.S. -/',
'import Restricted.BoxDec','import Restricted.BoxCode',
'open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1','','namespace Restricted','',
'def boxInstr : List instruction := [']
out.append(',\n'.join('  '+i for i in ins)+']')
out+=['','theorem boxInstr_length : boxInstr.length = 136 := by rfl','',
'theorem box_decodes (k : Nat) (hk : k < boxCode.length) (u : St) (m : BitVec 64) (h : Mach u m) :',
'    ext_decode boxCode[k] u = .ok (boxInstr[k]\'(by rw [boxInstr_length]; exact hk)) u := by',
'  match k, hk with']
for n,w in enumerate(words): out.append('  | %d, _ => exact dec_%s u m h'%(n,w[2:10]))
out+=['  | n + 136, h => exact absurd h (by simp [boxCode])','','end Restricted','']
open('Clock/BoxTable.lean','w').write('\n'.join(out))
