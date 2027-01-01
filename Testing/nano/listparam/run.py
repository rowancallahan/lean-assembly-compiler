#!/usr/bin/env python3
"""run.py: the list-parameter probes of Testing/notes/LIST_PARAM.md (UNPROVEN glue, test data).
Every ./*.lean is compiled by the committed B2 (qemu-riscv64 + shim_rv). B2's verdict must equal EXPECT below; every
program must be accepted by Lean (Prelude + the file); an accepted one must give Lean's `#eval m INPUT` on qemu.
Needs riscv64-linux-gnu-gcc, qemu-riscv64(-static), lean (~/.elan/bin or PATH). About 1 min."""
import glob, os, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../v2self/run")); import runcode as RC   # accept / reject / crash

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
V = os.path.join(ROOT, 'Testing', 'nano', 'v2self')
W = tempfile.mkdtemp()
INPUT = b'ABCDEFGH'
# True = B2 accepts.  Rejected ones: the first lone `List UInt8` parameter is typed as the input (ParSpec.pickPs).
EXPECT = dict(a1_only_o=False, a2_named_x=False, a3_input_other_name=True, a4_input_last_pos=False,
              a5_dummy_input_first=True, a6_two_bufs=True, a7_three_bufs_ro=True, a8_group=True, a9_group_first=False,
              b1_pair_state=True, b2_pair_param=True, b3_loop_only_o=False, b4_m_other_name=True,
              b5_buf_then_input_loop=True, c1_fnv1a_out_param=False)
Q = shutil.which('qemu-riscv64') or shutil.which('qemu-riscv64-static')
LEAN = os.path.expanduser('~/.elan/bin/lean') if os.path.exists(os.path.expanduser('~/.elan/bin/lean')) else 'lean'
assert Q, 'run.py: no qemu-riscv64'
SHIM = os.path.join(W, 'shim_rv')
subprocess.run(['riscv64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_rv.c'), '-o', SHIM], check=True)
PRE = open(os.path.join(ROOT, 'Nano', 'Main', 'Prelude.lean')).read()


def run(code, inp):
    return RC.output([Q, SHIM, code], inp)


files = sorted(glob.glob(os.path.join(HERE, '*.lean')))
assert sorted(os.path.basename(f)[:-5] for f in files) == sorted(EXPECT), 'run.py: EXPECT and the files differ'
for f in files:
    n = os.path.basename(f)[:-5]
    src = open(f).read()
    ref = os.path.join(W, n + '_ref.lean')
    open(ref, 'w').write('set_option linter.unusedVariables false\n' + PRE + '\n' + src
                         + '\n#eval IO.println (m [%s])\n' % ', '.join(str(b) for b in INPUT))
    r = subprocess.run([LEAN, ref], capture_output=True, text=True, check=False)
    assert r.returncode == 0, 'run.py: Lean rejects %s: %s' % (n, r.stdout[-300:])
    lean_out = bytes(int(t) for t in r.stdout.strip().strip('[]').split(',') if t.strip())
    code = os.path.join(W, n + '.bin')
    open(code, 'wb').write(RC.compiled([Q, SHIM, os.path.join(V, 'B2.bin')], src.encode()) or b'')
    acc = os.path.getsize(code) > 0
    assert acc == EXPECT[n], 'run.py: %s: B2 %s, expected %s' % (n, 'accepts' if acc else 'rejects', EXPECT[n])
    if acc:
        out = run(code, INPUT)
        assert out == lean_out, 'run.py: MISCOMPILE %s: qemu %r, Lean %r' % (n, out, lean_out)
    print('%-26s %s' % (n, 'accepted, = Lean' if acc else 'rejected (Lean accepts)'))
print('run.py: %d probes OK (%d accepted, all = Lean)' % (len(files), sum(EXPECT.values())))
