#!/usr/bin/env python3
"""TRIAL: oracle.py: does nano's own reading of a program compute Lean's `m`? For many programs at once.
usage: oracle.py [-j JOBS] [-t SECONDS] [--text-in-kernel] < LIST > VERDICTS     LIST: one program per line, `ID<tab>USER.lean<tab>TEXT.nano`
(TEXT: what nano's front end gets; leave it out if it is USER itself). One line of JSON per program, in the order of LIST: id, verdict, detail, ms:
  proved        Lean's kernel accepted `CodeComputes text m` (detail: the theorem's name; `correct_if_read`: "nano reads the text as this table" was computed
                by compiled code; with --text-in-kernel the kernel checks that too, which takes seconds per program)
  different     nano's program and Lean's `m` give different outputs (detail: an input and both outputs). A bug in nano's front end.
  refused       no proof, and no difference on 48 inputs (detail: why). Says nothing about nano.
  wrong_accept  nano accepts TEXT, but Lean gives an error for USER (detail: the first one). A bug in nano's front end.
  no_term       nano's compiler accepts TEXT, but the reference front end cannot write it as a Lean term (its last stage, `emit`): no theorem speaks of it, nothing
                is proved; no difference on 48 inputs
  lean_rejects  neither accepts it (detail: Lean's first error)
  nano_rejects  Lean accepts USER, nano's reference front end (ExprSpec.emitXs) rejects TEXT (detail: the stage)
  timeout       more than SECONDS (default 30)
  lean_crashes  Lean itself crashes on USER, also without this tool (e.g. a Nat shifted by 2^64 - 1); nano's answer is not known
  tool_bug      the kernel refused the tool's proof, or the worker died
From Python: `from oracle import check; check([(id, user, text), ..], jobs=4)` gives the list of dicts. PGLIB: another copy of the library."""
import argparse, json, os, queue, select, subprocess, sys, threading
H = os.path.dirname(os.path.abspath(__file__))
class Worker:
    def __init__(s, kernel):
        root = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip()
        env = dict(os.environ, LEAN_PATH=os.environ.get('PGLIB', H + '/.lake/build/lib/lean') + f':{root}/lib/lean')
        env.pop('NANO_TEXT', None)
        if not kernel: env['NANO_TEXT'] = 'skip'
        s.env = env; s.p = subprocess.Popen(['lean', '--tstack=400000', '-DmaxRecDepth=100000', H + '/OracleRun.lean'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
        s.err = b''; threading.Thread(target=s.drain, daemon=True).start()
        assert s.line(120) == b'ready\n', 'the worker does not start: ' + s.err.decode()[-2000:]
    def drain(s):
        for l in s.p.stderr: s.err = (s.err + l)[-4000:]
    def line(s, t):
        b = b''                                     # unbuffered read of one line, with a time limit
        while not b.endswith(b'\n'):
            if not select.select([s.p.stdout], [], [], t)[0]: return None
            c = os.read(s.p.stdout.fileno(), 65536)
            if not c: return b''
            b += c
        return b
    def ask(s, item, t):
        s.err = b''; s.p.stdin.write(('\t'.join(item) + '\n').encode()); s.p.stdin.flush(); r = s.line(t)
        if r:
            m = open(f'/proc/{s.p.pid}/statm').read().split()
            if (int(m[1]) - int(m[2])) * 4096 > 2e9: s.p.stdin.close(); s.p.wait()       # a worker that has grown past 2 GB is replaced
            return json.loads(r)
        s.p.kill(); s.p.wait()
        if r is not None:                            # the worker died: does Lean die on USER alone?
            c = subprocess.run(['lean', item[1]], capture_output=True, text=True, env=s.env)
            if 'INTERNAL PANIC' in c.stderr: return dict(id=item[0], verdict='lean_crashes', detail=c.stderr[-300:], ms=0)
        return dict(id=item[0], verdict='timeout' if r is None else 'tool_bug', detail=f'more than {t} s' if r is None else 'the worker died: ' + s.err.decode()[-300:], ms=t * 1000 if r is None else 0)
def check(items, jobs=4, timeout=30, kernel=False, each=None):
    items = [tuple(map(str, i)) for i in items]; q = queue.Queue(); res = [None] * len(items); fail = []
    for k, i in enumerate(items): assert len(i) == 3 and not any('\t' in x or '\n' in x for x in i), i; q.put((k, i))
    def run():
        try:
            w = None
            while True:
                try: k, i = q.get_nowait()
                except queue.Empty: break
                if w is None or w.p.poll() is not None: w = Worker(kernel)
                r = w.ask(i, timeout); assert r['id'] == i[0], (r, i); res[k] = r
                if each: each(r)
            if w and w.p.poll() is None: w.p.stdin.close(); w.p.wait()
        except BaseException as e: fail.append(e); raise
    ts = [threading.Thread(target=run) for _ in range(min(jobs, max(1, len(items))))]
    for t in ts: t.start()
    for t in ts: t.join()
    if fail: raise fail[0]
    assert all(res); return res
if __name__ == '__main__':
    a = argparse.ArgumentParser(); a.add_argument('-j', type=int, default=4); a.add_argument('-t', type=int, default=30); a.add_argument('--text-in-kernel', action='store_true'); a = a.parse_args()
    items = [l.rstrip('\n').split('\t') for l in sys.stdin if l.strip()]; items = [i if len(i) == 3 else i + [i[1]] for i in items]
    for r in check(items, a.j, a.t, a.text_in_kernel): print(json.dumps(r))
