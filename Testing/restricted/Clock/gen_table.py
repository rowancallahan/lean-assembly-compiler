# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# Writes Clock/Table.lean from the `dec_` theorems of Restricted/. Run in Testing/restricted.
import re

rows = {}
for f in ('Restricted/KernelDec.lean', 'Restricted/BoxDec.lean'):
    src = open(f).read()
    found = re.findall(r'^theorem dec_([0-9a-f]{8}) .*?ext_decode 0x\1#32 u = \.ok (.*?) u := by', src, re.M | re.S)
    assert len(found) == len(re.findall(r'^theorem dec_', src, re.M))
    for w, i in found:
        i = ' '.join(i.split())
        assert i.startswith('(') and i.endswith(')') and w not in rows
        rows[w] = i[1:-1]

out = '''/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Made by gen_table.py: each word of our Machine-mode code outside `decide`, what it decodes to. -/
import Restricted.KernelDec

namespace ClockSteps
open LeanRV64D LeanRV64D.Functions Sail Restricted

set_option maxRecDepth 100000

def table : List (BitVec 32 × instruction) := [
''' + ',\n'.join(f'  (0x{w}#32, {i})' for w, i in sorted(rows.items())) + ''']

theorem table_decodes : ∀ p ∈ table, ∀ u m, Mach u m → ext_decode p.1 u = .ok p.2 u := by
  unfold table
''' + ''.join(f'  refine List.forall_mem_cons.2 ⟨dec_{w}, ?_⟩\n' for w in sorted(rows)) + '''  exact fun _ h => nomatch h

end ClockSteps
'''
open('Clock/Table.lean', 'w').write(out)
print(len(rows))
