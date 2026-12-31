// SPDX-License-Identifier: GPL-2.0-only
importScripts("machine.js", "data.js");
const bytes = s => Uint8Array.from(atob(s), c => c.charCodeAt(0)), B = 512;
let m, queue = [], busy = false, own = [];
const num = (...v) => new Uint8Array(new Uint32Array(v).buffer), join = l => { const o = new Uint8Array(l.reduce((n, b) => n + b.length, 0)); let i = 0; for (const b of l) { o.set(b, i); i += b.length; } return o; };
// the block of fonts and files with some texts added: what desk/files.py does
function pack(old, more) {
  const v = new DataView(old.buffer), g = a => v.getUint32(a - B, true), big = g(512), table = g(516), n = g(520), cut = (a, k) => old.slice(a - B, a - B + k), f = [];
  for (let i = 0; i < n; i++) { const e = table + 20 * i; f.push([g(e), cut(g(e + 4), g(e + 8)), cut(g(e + 12), g(e + 16)), g(e + 12)]); }
  const rows = [], parts = []; let at = table + 20 * (n + more.length); const add = b => { parts.push(b); at += b.length; };
  for (const [k, name, data, was] of f) { const p = at; add(name); const d = at; if (k === 3) { const w = new DataView(data.buffer), c = w.getUint32(0, true); for (let j = 1; j <= c + 1; j++) w.setUint32(4 * j, w.getUint32(4 * j, true) - was + d, true); } add(data); rows.push(num(k, p, name.length, d, data.length)); }
  for (const { name, text } of more) { const p = at, q = Uint8Array.from(name, c => c.charCodeAt(0)); add(q); const d = at, starts = [0]; text.forEach((c, i) => { if (c === 10 && i + 1 < text.length) starts.push(i + 1); }); if (!text.length) starts.pop();
    if (starts.length > 4095) throw Error("more than 4,095 lines"); const a = d + 4 * starts.length + 8, end = text.length && text[text.length - 1] !== 10 ? 1 : 0; add(num(starts.length, ...starts.map(s => a + s), a + text.length + end)); add(text); rows.push(num(3, p, q.length, d, at - d)); }
  const o = join([num(big, table, n + more.length, at), old.slice(16, table - B), ...rows, ...parts]); if (o.length + B !== at) throw Error("pack"); if (at > 1 << 20) throw Error("too large: all files together have 1 MB"); return o;
}
const draw = (y, n, b) => { const c = new Uint8ClampedArray(b); for (let i = 3; i < c.length; i += 4) c[i] = 255; postMessage({ y, n, c }, [c.buffer]); };
async function work() {
  if (busy) return; busy = true;
  try { while (queue.length) { const e = queue.shift();
    if (e.size) m = null, own = e.own ? [...own, e.own] : own, m = await machine(bytes(WASM), { step: bytes(STEP), paint: bytes(PAINT), desk: bytes(DESK) }, pack(bytes(FILES), own), ...e.size);
    else if (!m) continue; else m.event(e.key || 0, e.time ? m.time(e.time) : null);
    const s = m.steps(), t = performance.now(); m.go(draw); postMessage({ done: 1, steps: m.steps() - s, ms: performance.now() - t, clock: !!e.time, names: own.map(f => f.name) }); await new Promise(r => setTimeout(r)); } }
  catch (x) { m = null; if (own.length && /large|lines/.test(x.message)) own.pop(); postMessage({ error: String(x.message || x) }); }
  busy = false;
}
onmessage = ({ data }) => { if (data.time && (queue.length || busy)) return; queue.push(data); work(); };      // keys go first: a tick of the clock is dropped while there is work
