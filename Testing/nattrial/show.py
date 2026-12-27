"""show.py SEED [int]: the program, and what the tool says"""
import sys, subprocess, os
import natfuzz as F
if 'int' in sys.argv: import intfuzz; mk = intfuzz.program
else: mk = F.program
t, w, ins = mk(int(sys.argv[1])); d = os.environ.get('W', '/tmp')
open(d + '/show.lean', 'w').write(f'import NatGen\nnamespace NanoUser\n{t}\nend NanoUser\nnamespace NanoUser\nnat_prove "{d}/show"\n')
print(t[len(F.PRE):]); r = subprocess.run(['lean', '--tstack=400000', '-DElab.async=false', '-DmaxRecDepth=100000', d + '/show.lean'], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=F.H + '/.lake/build/lib/lean', NANO_TEXT_LIMIT='0'))
print(r.stdout[:int(os.environ.get('C', '1500'))])
