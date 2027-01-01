#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-only
"""test.py OUT DIR: after sandbox/build.sh OUT ../nano and js/build.sh DIR MUSLDIR. QuickJS in the sandbox in QEMU: own scripts, zod, diff and the single-file ones of its own tests print what the same QuickJS prints on Linux. Left out: what asks for time, threads, other programs, or fails on Linux."""
import glob,os,subprocess,sys,tempfile,time,re
O,D=map(os.path.abspath,sys.argv[1:3]); W=os.path.dirname(os.path.abspath(__file__))+"/../.."; sys.path[:0]=[W+"/gnu",W+"/sandbox"]
import disk,run
B=open(D+"/qjs","rb").read(); L=D+"/linux/qjs"; T=D+"/src/tests"
def linux(files,words,stdin=b""):
    with tempfile.TemporaryDirectory() as t:
        for n,d in files.items(): open(t+"/"+n,"wb").write(d)
        r=subprocess.run([L]+words,cwd=t,input=stdin,capture_output=True,timeout=20); return run.status(run.screen(r.stdout+r.stderr),r.returncode)
own={
"modern.js":b"""class A { #x = 1; get x() { return this.#x } static make() { return new A() } }
console.log(A.make().x, [1,2,3].map(v => v ** 2).at(-1), {...{a: 1}, b: 2}.b, null ?? 'd', ({})?.q?.r);
function* g() { let i = 0; while (i < 3) yield i++ } console.log([...g()].join());
console.log(2n ** 200n, 0.1 + 0.2, new Map([[1, {k: [1, 2]}]]).get(1).k.length, `t${1 + 1}`);
console.log('2027-01-01'.match(/(?<y>\\d+)-(?<m>\\d+)/).groups.y, JSON.stringify({a: [1, {b: null}]}), 'na\\u00efve'.normalize('NFD').length);
const p = new Proxy({}, {get: (_, k) => 'got ' + String(k)}); console.log(p.hello);
(async () => { for await (const v of (async function* () { yield 1; yield 2 })()) console.log('async', v); try { await Promise.reject(new Error('no')) } catch (e) { console.log(e.message) } })();
""",
"files.js":b"""import * as std from 'qjs:std'; import * as os from 'qjs:os';
const f = std.open('note.txt', 'w'); f.puts('one\\ntwo\\n'); f.close(); console.log(std.loadFile('note.txt').split('\\n').length, os.readdir('.')[0].includes('note.txt')); os.remove('note.txt'); console.log(std.loadFile('note.txt'));
""",
"throw.js":b"function f() { throw new TypeError('on purpose') }\nf()\n",
}
zod=open(D+"/zod.mjs","rb").read()
own_zod=zod+b"""
const Tool = z.object({ tool: z.enum(['read', 'write', 'run']), path: z.string().min(1), limit: z.number().int().max(100).default(10) });
console.log(JSON.stringify(Tool.parse({ tool: 'read', path: 'a.txt' }))); const r = Tool.safeParse({ tool: 'rm', path: '', limit: 1.5 }); console.log(r.success, r.error.issues.map(i => i.path + ': ' + i.message).join(' | '));
"""
own_diff=b"globalThis.self = globalThis;\n"+open(D+"/diff.js","rb").read()+b"""
const D = globalThis.Diff; const patch = D.createPatch('a.txt', 'one\\ntwo\\nthree\\n', 'one\\n2\\nthree\\nfour\\n'); console.log(patch); console.log(JSON.stringify(D.applyPatch('one\\ntwo\\nthree\\n', patch)));
"""
def case(label,words,files,stdin=b""): return {"tool":"qjs","label":label,"prog":"QJS","exe":None,"words":words,"files":files,"stdin":stdin}
C=[case(n,[n],{n:s}) for n,s in own.items()]+[case("zod.mjs",["zod.mjs"],{"zod.mjs":own_zod}),case("diff.js",["diff.js"],{"diff.js":own_diff})]
skip=[]
ass=open(T+"/assert.js","rb").read()
for p in sorted(glob.glob(T+"/*.js")):
    n=os.path.basename(p); s=open(p,"rb").read()
    if n=="assert.js" or 0 in s or len(s)>60000 or len(n)>40: continue
    imp=set(re.findall(rb"(?:from|import)\s*\(?[\"']([^\"']+)",s))-{b"./assert.js",b"qjs:std",b"qjs:os",b"qjs:bjson",b"bjson"}
    if imp or re.search(rb"Worker|Atomics|setTimeout|Date|performance|signal|exec\(|FILE|test_wr_file|gc\(",s): skip.append(n); continue
    C.append(case(n,[n],{n:s,"assert.js":ass}))
want=[]; keep=[]
for c in C:
    try: w=linux(c["files"],c["words"])
    except subprocess.TimeoutExpired: skip.append(c["label"]); continue
    if "assert.js" in c["files"] and "status" in w: skip.append(c["label"]+" (fails on linux)"); continue
    keep.append(c); want.append(w)
print(len(keep),"scripts;",len(skip),"left out",flush=True)
t=time.time(); got=run.box(O,{"QJS":B},keep); print("box %.0f s"%(time.time()-t)); bad=0
RN="MUST FIX BEFORE SHIPPING: random numbers from one source only, not for real keys\n"
for c,(g,_),w in zip(keep,got,want):
    g=g.replace(RN,"")
    if g!=w: bad+=1; print("BAD",c["label"],"\n  box:",repr(g[-350:]),"\n  linux:",repr(w[-350:]))
print(len(keep)-bad,"of",len(keep),"the same as on Linux")
assert not bad
