// SPDX-License-Identifier: GPL-2.0-only
// The base of the window manager for a web page: what desk/base does with the firmware is done here with the browser. nano's three programs are the same RISC-V machine code as in desk/build.sh. Not proved.
const MB = 1 << 20, NAMES = ["step", "paint", "desk"];
async function machine(wasm, code, files, W, H, WORK = 48) {
  const { instance: { exports: e } } = await WebAssembly.instantiate(wasm, {});
  const base = (e.heap() + 65536 & ~65535) >>> 0, win = base + MB, work = win + 32 * MB, top = work + WORK * MB; e.memory.grow(Math.ceil((top + 65536 - e.memory.buffer.byteLength) / 65536));
  let u8 = new Uint8Array(e.memory.buffer), dv = new DataView(e.memory.buffer), at = base; const p = [];
  for (const n of NAMES) { u8.set(code[n], at); const c = at; at += code[n].length + 15 & ~15; p.push({ c, d: at, n: e.decode(c, code[n].length, at) }); at += code[n].length * 2 + 15 & ~15; }
  if (at > win) throw Error("no room for the code");
  const w4 = (a, ...v) => v.forEach((x, i) => dv.setUint32(win + a + 4 * i, x, true)), INFO = 0x1200000;
  w4(0x1300000, W, H, W, 0); u8.set(files, win + 0x1340000);
  let todo = [], steps = 0; const m = { W, H, dirty: [], steps: () => steps };
  const run = (k, len) => { const q = p[k], r = e.run(q.d, q.n, q.c, win, len, work, top, win + 0x200000); steps += e.steps(); if (r !== 0 && r !== 1 && r !== -1 && r !== -2) throw Error(`${NAMES[k]}: status ${r}`); w4(INFO, r === 0 || r === 1 ? 0 : 1, 0, e.length(), 0); if (k === 2) { if (r !== 0) throw Error("desk gave up"); todo = Array.from(new Uint32Array(u8.slice(win + 0x200000, win + 0x200000 + e.length()).buffer)); } };
  // the records up to the next wait; draw(y, lines, bytes) puts a part of the picture on the screen
  m.go = draw => { for (;;) { if (todo.length < 4) throw Error("no more records"); const [a, b, c, o] = todo.splice(0, 4); switch (o & 255) {
    case 1: u8.copyWithin(win + b, win + a, win + a + c); break;
    case 2: w4(a, b, c); break;
    case 3: run(a, b); break;
    case 5: return;
    case 6: draw(b, c, u8.subarray(win + a, win + a + c * (o >>> 8))); break;
    default: throw Error("STOP"); } } };
  m.event = (key, time) => { w4(INFO + 24, key, 0, time ? 1 : 0, 0); u8.set(time || new Uint8Array(16), win + INFO + 40); };
  m.time = d => { const t = new Uint8Array(16); new DataView(t.buffer).setUint16(0, d.getUTCFullYear(), true); t.set([d.getUTCMonth() + 1, d.getUTCDate(), d.getUTCHours(), d.getUTCMinutes(), d.getUTCSeconds()], 2); return t; };
  run(2, 528); return m;
}
if (typeof module !== "undefined") module.exports = { machine };
