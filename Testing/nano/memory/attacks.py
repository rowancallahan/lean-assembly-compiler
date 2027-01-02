"""attacks.py DIR: the programs of Testing/notes/OWN_BORROW.md, one file each: u.., v.. ordinary uses, a.., b.. a buffer written under one name and read under another (b.. through structures, sums, Option, Nat).  All are valid Lean."""
import sys
P = {
    'u01 read twice': 'def rdo (o : Buf × UInt64) (j : UInt64) : UInt64 :=\n  let (b, n) := o; if j < bsize b then bget b j else n\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := rdo (b, 1) 0; let y := rdo (b, 1) 3; x * 2 + y\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u02 read then write': 'def rdo (o : Buf × UInt64) (j : UInt64) : UInt64 :=\n  let (b, n) := o; if j < bsize b then bget b j else n\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := rdo (b, 1) 0; let c := bset b 0 x; bget c 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u03 through two names': 'def h (o : Buf × UInt64) : UInt64 := let p := o; let (b, n) := p; let c := b; bget c 0 + n\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, 1); let y := h (b, 2); x + y\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u04 alias passed to a reader': 'def rdo (o : Buf × UInt64) (j : UInt64) : UInt64 :=\n  let (b, n) := o; if j < bsize b then bget b j else n\ndef h (o : Buf × UInt64) : UInt64 := let (b, n) := o; rdo (b, n) 0 + bget b 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, 1); bget b 0 + x\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u05 owned name renamed, written': 'def g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := b; let d := bset c 0 5; bget d 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u06 one buffer read, the other written': 'def h (o : Buf × Buf) : Buf := let (b, c) := o; bset c 0 (bget b 0)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := bpush bnew 2; let d := h (b, c); bget d 0 + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u07 renamed state in a loop': 'def l : Nat → Buf → UInt64 → UInt64\n  | 0, b, s => s\n  | n + 1, b, s => let c := b; l n c (s + bget c 0)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := l 3 b 0; x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a01 write the new name, read the old': 'def h (o : Buf × UInt64) : UInt64 := let (b, n) := o; let c := bset b 0 40; let (d, k) := o; bget c 0 + bget d 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a02 callee writes the new name, caller reads': 'def h (o : Buf × UInt64) : Buf := let (b, n) := o; bset b 0 40\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := h (b, 1); bget c 0 + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a03 same through a push': 'def h (o : Buf × UInt64) : Buf := let (b, n) := o; bpush b 40\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := h (b, 1); bsize c * 10 + bsize b\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a04 the new name is returned, caller writes it': 'def h (o : Buf × UInt64) : Buf := let (b, n) := o; b\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := h (b, 1); let d := bset c 0 9; bget d 0 + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a05 returned in a pair': 'def h (o : Buf × UInt64) : Buf × UInt64 := let (b, n) := o; (b, n)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let (c, k) := h (b, 1); let d := bset c 0 9; bget d 0 + bget b 0 + k\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a06 returned from a branch': 'def h (o : Buf × UInt64) : Buf := let (b, n) := o; if n < 5 then b else bnew\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := h (b, 1); let d := bset c 0 9; bget d 0 + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a07 same buffer read-only and written': 'def h (o : Buf × UInt64) (w : Buf) : UInt64 := let (b, n) := o; let c := bset w 0 40; bget c 0 + bget b 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1) b\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a08 passed on to a writer': 'def w (b : Buf) : Buf := bset b 0 40\ndef h (o : Buf × UInt64) : UInt64 := let (b, n) := o; let c := w b; let (d, k) := o; bget c 0 + bget d 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a09 written in a loop state': 'def l : Nat → Buf → UInt64\n  | 0, b => bget b 0\n  | n + 1, b => l n (bset b 0 (bget b 0 + 1))\ndef h (o : Buf × UInt64) : UInt64 := let (b, n) := o; l 3 b\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, 1); x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    "a10 a loop swaps a reader's and a writer's state": 'def l : Nat → Buf → Buf → UInt64\n  | 0, b, c => bget b 0 * 10 + bget c 0\n  | n + 1, b, c => let d := b; l n (bset c 0 (bget d 0 + 1)) d\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := bpush bnew 2; let x := l 3 b c; x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a11 written under a third name': 'def h (o : Buf × UInt64) : UInt64 := let p := o; let (b, n) := p; let c := b; let d := bpush c 5; bsize d\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, 1); x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a12 both halves of a pair are one buffer': 'def h (o : Buf × Buf) : UInt64 := let (b, c) := o; let d := bset b 0 40; bget d 0 + bget c 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, b)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a13 owned name renamed, old one read': 'def g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := b; let d := bset c 0 5; bget d 0 + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a14 owned name renamed, both read': 'def g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let c := b; bget c 0 + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a15 renamed inside an if, written after': 'def h (o : Buf × UInt64) : UInt64 := let (b, n) := o; let d := b; if n < 5 then (let c := bset d 0 7; bget c 0) else n\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, 1); x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a16 written while pinned': 'def h (o : Buf × UInt64) : UInt64 := let (b, n) := o; bget b (bsize (bpush b 1) - 2)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a17 a pair lends and gives the same buffer': 'def h (o : Buf × UInt64) (w : Buf) : UInt64 := let c := w; let (b, n) := o; let c := bset c 0 7; bget b 0 + bget c 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1) b\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a18 written inside the same argument list': 'def h (o : Buf × UInt64) (j : UInt64) : UInt64 := let (b, n) := o; bget b 0 + j\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1) (bget (bset b 0 9) 0)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a19 written inside the same pair': 'def h (o : Buf × UInt64) : UInt64 := let (b, n) := o; bget b 0 + n\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, bget (bset b 0 9) 0)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a20 pair to an owned parameter, then read': 'def h (o : Buf × UInt64) : UInt64 := let (b, n) := o; let c := bset b 0 40; bget c 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, 1); x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a21 pair lent, one half owned': 'def h (o : Buf × Buf) : UInt64 := let (b, c) := o; let d := bset c 0 40; bget b 0 + bget d 0\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, b); x\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a22 pair in a let, both names used': 'def g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let p := (b, bsize b); let (c, k) := p; let d := bset c 0 9; bget d 0 + bget b 0 + k\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'a23 loop state given as a pair of one buffer': 'def l : Nat → Buf × Buf → UInt64 → UInt64\n  | 0, p, s => s\n  | n + 1, p, s => let (b, c) := p; let d := bset b 0 (s + 1); l n (d, c) (s + bget c 0)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; l 3 (b, b) 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u08 read a size in the same pair': 'def h (o : Buf × UInt64) : UInt64 := let (b, n) := o; bget b (n - 1)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := h (b, bsize b); x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u09 lent, then given away': 'def rdo (o : Buf × UInt64) (j : UInt64) : UInt64 :=\n  let (b, n) := o; if j < bsize b then bget b j else n\ndef w (o : Buf × UInt64) : Buf × UInt64 := let (b, n) := o; (bpush b n, n + 1)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := rdo (b, 1) 0; let (c, k) := w (b, x); bget c 0 + k\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u10 two readers of one buffer': 'def h (o p : Buf × UInt64) : UInt64 := let (b, n) := o; let (c, k) := p; bget b 0 + bget c 0 + n + k\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; h (b, 1) (b, 2)\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
    'u11 loop reads a pair': 'def l : Nat → Buf × UInt64 → UInt64 → UInt64\n  | 0, p, s => s\n  | n + 1, p, s => let (b, k) := p; l n (b, k + 1) (s + bget b 0)\ndef g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; let x := l 3 (b, 1) 0; x + bget b 0\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n',
}
# the same attacks through structures, sums, Option and Nat
O = "structure O where\n  buf : Buf\n  n : UInt64\n"
W2 = "structure Two where\n  p : Buf\n  q : Buf\n"
SU = "inductive S where\n  | look (n : UInt64)\n  | wri (k : UInt64)\n"   # a sum cannot hold a buffer in nano; here it says who writes
G = "def g (a : UInt64) : UInt64 :=\n  let b := bpush bnew a; "
M = "\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n"
RD = "def rdo (o : O) : UInt64 := bget o.buf 0 + o.n\n"
RS = "def f (s : S) (p : Buf × UInt64) : UInt64 := let (b, k) := p; match s with | .look n => bget b 0 + n | .wri n => k + n\n"
P |= {
    'v01 structure lent twice as an argument': O + RD + G + 'rdo ⟨b, 1⟩ + rdo ⟨b, 2⟩ + bget b 0' + M,
    'v02 a list lent beside a sum': SU + RS + G + 'f (.look 1) (b, 3) + f (.wri 2) (b, 4) + bget b 0' + M,
    'v03 renamed structure read': O + RD + 'def h (o : O) : UInt64 := let p := o; rdo p + rdo o\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'v04 some of a structure lent': O + 'def f (o : Option O) : UInt64 := match o with | some p => bget p.buf 0 + p.n | none => 3\n' + G + 'f (some ⟨b, 1⟩) + f (some ⟨b, 2⟩) + bget b 0' + M,
    'v05 a Nat beside a lent list': 'def f (p : Buf × UInt64) (n : Nat) : UInt64 := let (b, k) := p; if n < 3 then bget b 0 else k\n' + G + 'f (b, 1) 2 + f (b, 9) 5 + bget b 0' + M,
    'b01 structure renamed, written, old one read': O + 'def h (o : O) : UInt64 := let p := o; let q : O := { p with buf := bset p.buf 0 40 }; bget q.buf 0 + bget o.buf 0\n' + G + 'h ⟨b, 1⟩' + M,
    'b02 structure renamed and returned, then written': O + 'def h (o : O) : O := let p := o; p\n' + G + 'let r := h ⟨b, 1⟩; let c := bset r.buf 0 9; bget c 0 + bget b 0' + M,
    'b03 one buffer in both fields, one written': W2 + 'def h (t : Two) : UInt64 := let c := bset t.p 0 40; bget c 0 + bget t.q 0\n' + G + 'h ⟨b, b⟩' + M,
    'b04 written beside the structure that lends it': O + 'def h (o : O) (j : UInt64) : UInt64 := bget o.buf 0 + j\n' + G + 'h ⟨b, 1⟩ (bget (bset b 0 9) 0)' + M,
    'b05 written inside the structure that lends it': O + RD + G + 'rdo ⟨b, bget (bset b 0 9) 0⟩' + M,
    'b06 a sum chooses the writer': SU + 'def h (s : S) (p : Buf × UInt64) : UInt64 := let (b, k) := p; let c := b; match s with | .look n => bget c 0 + n | .wri n => let d := bset c 0 n; bget d 0 + bget b 0\n' + G + 'h (.wri 9) (b, 1)' + M,
    'b07 a sum chooses the writer, list read after': SU + 'def h (s : S) (p : Buf × UInt64) : UInt64 := let (b, k) := p; match s with | .look n => bget b 0 + n | .wri n => let d := bset b 0 n; bget d 0\n' + G + 'let x := h (.wri 9) (b, 1); x + bget b 0' + M,
    'b08 written in the field of a sum': SU + RS + G + 'f (.look (bget (bset b 0 9) 0)) (b, 1)' + M,
    'b13 written in the field of a sum, after the pair': SU + 'def h (p : Buf × UInt64) (s : S) : UInt64 := let (b, k) := p; match s with | .look n => bget b 0 + n | .wri n => k + n\n' + G + 'h (b, 1) (.look (bget (bset b 0 9) 0))' + M,
    'b09 Option of a structure, written by the reader': O + 'def h (o : Option O) : UInt64 := match o with | some p => let c := bset p.buf 0 9; bget c 0 | none => 3\n' + G + 'let x := h (some ⟨b, 1⟩); x + bget b 0' + M,
    'b10 loop keeps an old structure and writes the new one': O + 'def l : Nat → O → O → UInt64\n  | 0, o, p => bget o.buf 0 * 10 + bget p.buf 0\n  | n + 1, o, p => l n { o with buf := bset o.buf 0 (bget o.buf 0 + 7) } o\n' + G + 'let c := bpush bnew 2; l 3 ⟨b, 1⟩ ⟨c, 1⟩' + M,
    'b11 a loop over a sum, the list written in a step': SU + 'def l : Nat → S → Buf → UInt64 → UInt64\n  | 0, s, b, t => t\n  | n + 1, s, b, t => match s with | .look k => l n (.wri 5) b (t + bget b 0) | .wri k => let c := b; let d := bset c 0 (t + k); l n (.look 1) b (t + bget d 0)\n' + G + 'l 3 (.look 1) b 0' + M,
    'b12 a Nat chooses the writer': 'def h (p : Buf × UInt64) (n : Nat) : Buf := let (b, k) := p; let c := b; if n < 3 then c else bset c 0 k\n' + G + 'let c := h (b, 9) 5; bget c 0 + bget b 0' + M,
}
# a new structure around a read-only list, in a `let` (change 3), then a write through each name; two names with one hash
N2 = O + "structure T where\n  o : O\n  k : UInt64\n"
Q = "let q : O := { o with n := 3 }; "
P |= {
    'w01 with around a read-only list, both read': O + RD + 'def h (o : O) : UInt64 := ' + Q + 'rdo q + rdo o\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'w02 two layers of with': O + RD + 'def h (o : O) : UInt64 := ' + Q + 'let r : O := { q with n := q.n + 1 }; rdo q + rdo o + rdo r\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'w03 nested structure around a read-only list': N2 + RD + 'def h (o : O) : UInt64 := let t : T := { o := o, k := 2 }; rdo t.o + rdo o + t.k\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'w04 a loop state from with': O + RD + 'def l : Nat → O → UInt64 → UInt64\n  | 0, o, t => t\n  | n + 1, o, t => let q : O := { o with n := o.n + 1 }; l n q (t + rdo q + rdo o)\n' + G + 'l 3 ⟨b, 1⟩ 0 + bget b 0' + M,
    'w05 one list read-only, one written, in one let': W2 + 'def h (p : Buf × UInt64) : UInt64 := let (b, k) := p; let t : Two := ⟨bpush bnew 4, b⟩; let c := bset t.p 0 k; bget c 0 * 10 + bget t.q 0 + bget b 0\n' + G + 'h (b, 1) + bget b 0' + M,
    'w09 with in a def that made the list': O + RD + G + 'let o : O := ⟨b, 1⟩; ' + Q + 'rdo q + rdo o' + M,
    'w10 the same as an argument': O + RD + G + 'let o : O := ⟨b, 1⟩; rdo { o with n := 3 } + rdo o' + M,
    'w11 a pair of a list to write and a list to read': 'def h (n b : Buf) : UInt64 := let (p, q) := (n, b); let c := bset p 0 1; bget c 0 * 10 + bget q 0 + bget b 0\n' + G + 'h (bpush bnew 4) b + bget b 0' + M,
    'w12 a structure written out around a read-only list': O + RD + 'def h (o : O) : UInt64 := let q : O := ⟨o.buf, 3⟩; rdo q + rdo o\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'c14 the read half of a pair written': 'def h (n b : Buf) : UInt64 := let (p, q) := (n, b); let c := bset q 0 40; bget c 0 + bget p 0 + bget b 0\n' + G + 'h (bpush bnew 4) b' + M,
    'c15 one list in both halves, one half written': 'def h (b : Buf) : UInt64 := let (p, q) := (b, b); let c := bset p 0 40; bget c 0 + bget q 0\n' + G + 'h b' + M,
    'w13 a read-only list and a number in one pair': 'def h (b : Buf) : UInt64 := let (p, k) := (b, bsize b); bget p 0 * 10 + bget b 0 + k\n' + G + 'h b + bget b 0' + M,
    'w14 a structure with a list, default of a dead arm': O + 'def h (b : Buf) : UInt64 := let q : Option O := none; match q with | none => bget b 0 | some r => r.n\n' + G + 'h b + bget b 0' + M,
    'w06 defs with one hash': 'def ab (b : Buf) : Buf := bset b 0 9\ndef bA (b : Buf) : Buf := bpush b 7\n' + G + 'let c := ab b; let d := bA c; bget d 0 * 10 + bget d 1' + M,
    'w07 variables with one hash': G + 'let ab := bget b 0 + 1; let bA := bget b 0 + 2; ab * 10 + bA' + M,
    'w08 a def name with the hash of a Lean name': 'def o51 (a : UInt64) : UInt64 := a\n' + G + 'o51 (bget b 0)' + M,
    'c01 with, new one written, old one read': O + RD + 'def h (o : O) : UInt64 := ' + Q + 'let c := bset q.buf 0 40; bget c 0 + bget o.buf 0\n' + G + 'h ⟨b, 1⟩' + M,
    'c02 with, old one written, new one read': O + RD + 'def h (o : O) : UInt64 := ' + Q + 'let c := bset o.buf 0 40; bget c 0 + bget q.buf 0\n' + G + 'h ⟨b, 1⟩' + M,
    'c03 with, written, the caller reads': O + 'def h (o : O) : UInt64 := ' + Q + 'let c := bset q.buf 0 40; bget c 0\n' + G + 'let x := h ⟨b, 1⟩; x + bget b 0' + M,
    'c04 with given back, the caller writes': O + 'def h (o : O) : O := ' + Q + 'q\n' + G + 'let r := h ⟨b, 1⟩; let c := bset r.buf 0 9; bget c 0 + bget b 0' + M,
    'c05 with on an owned list, both used': O + G + 'let o : O := ⟨b, 1⟩; ' + Q + 'let c := bset q.buf 0 9; bget c 0 + bget o.buf 0' + M,
    'c06 nested, written inside, outer read': N2 + 'def h (t : T) : UInt64 := let u : T := { t with k := 5 }; let c := bset u.o.buf 0 40; bget c 0 + bget t.o.buf 0\n' + G + 'h ⟨⟨b, 1⟩, 2⟩' + M,
    'c07 nested, the inner structure rebuilt and written': N2 + 'def h (o : O) : UInt64 := let t : T := ⟨{ o with n := 4 }, 2⟩; let c := bpush t.o.buf 6; bsize c * 10 + bsize o.buf\n' + G + 'h ⟨b, 1⟩' + M,
    'c08 through Option': O + 'def h (o : Option O) : UInt64 := match o with | some p => let q : O := { p with n := 3 }; let c := bset q.buf 0 9; bget c 0 + bget p.buf 0 | none => 3\n' + G + 'h (some ⟨b, 1⟩)' + M,
    'c09 a sum says who writes': O + SU + 'def h (s : S) (o : O) : UInt64 := ' + Q + 'match s with | .look n => bget q.buf 0 + n | .wri n => let c := bset q.buf 0 n; bget c 0\n' + G + 'let x := h (.wri 9) ⟨b, 1⟩; x + bget b 0' + M,
    'c10 through a loop state': O + 'def l : Nat → O → UInt64 → UInt64\n  | 0, o, t => t\n  | n + 1, o, t => ' + Q + 'let c := bset q.buf 0 (t + 1); l n o (t + bget c 0 + bget o.buf 0)\n' + G + 'l 3 ⟨b, 1⟩ 0' + M,
    'c11 a loop state keeps the old one': O + 'def l : Nat → O → O → UInt64\n  | 0, o, p => bget o.buf 0 * 10 + bget p.buf 0\n  | n + 1, o, p => ' + Q + 'l n { q with buf := bset q.buf 0 (bget o.buf 0 + 7) } o\n' + G + 'let c := bpush bnew 2; l 3 ⟨b, 1⟩ ⟨c, 1⟩' + M,
    'c12 one buffer twice in a new structure': W2 + 'def h (p : Buf × UInt64) : UInt64 := let (b, k) := p; let t : Two := ⟨b, b⟩; let c := bset t.p 0 40; bget c 0 + bget t.q 0\n' + G + 'h (b, 1)' + M,
    'c13 written beside itself in the let': W2 + 'def h (p : Buf × UInt64) : UInt64 := let (b, k) := p; let t : Two := ⟨b, bset b 0 9⟩; bget t.p 0 + bget t.q 0\n' + G + 'h (b, 1)' + M,
}
# aimed at one line of the rules each, with a planted mistake in that line (rules.lean, `bad`)
# d: a read-only slot takes read-only words only (`ro3`); planted 4: it also takes an owned list and leaves it with its owner
BUF = "let c := bpush (bpush bnew 2) 3; "
P |= {
    'd01 an owned list into a pair, then the old name written': G + 'let (p, k) := (b, bsize b); let c := bset b 0 (a + 9); bget c 0 * k + bget p 0' + M,
    'd02 an owned list into a pair, the old name given away': 'def w (b : Buf) : UInt64 := bget (bset b 0 77) 0\n' + G + 'let (p, k) := (b, bsize b); let y := w b; y * k + bget p 0' + M,
    'd03 an owned list into a pair, the old name grown': G + 'let (p, k) := (b, bsize b); let c := bpush b 7; bsize c * 10 + bsize p + k' + M,
    'd04 an owned structure under a new name, the old one written': O + G + 'let o : O := ⟨b, 1⟩; let q : O := { o with n := 2 }; let c := bset o.buf 0 (a + 9); bget c 0 + bget q.buf 0 + q.n' + M,
    'd05 the second of two lists lent, then written': G + BUF + 'let (p, q) := (c, b); let d := bset b 0 (a + 9); bget d 0 + bget q 0 + bget p 0' + M,
    'd06 in one arm of an if': G + 'let (p, k) := (b, bsize b); if a < 9 then (let c := bset b 0 (a + 9); bget c 0 + bget p 0) else bget p 0 + k' + M,
    'd07 in a step of a loop': 'def l : Nat → Buf → UInt64 → UInt64\n  | 0, b, t => t + bget b 0\n  | n + 1, b, t => let (p, k) := (b, bsize b); let c := bset b 0 (t + 9); l n c (t + bget p 0 + k)\n' + G + 'l 3 b 0' + M,
    'd08 lent, and the new name lent on': G + 'let (p, k) := (b, bsize b); let (q, j) := (p, k); let c := bset b 0 (a + 9); bget c 0 + bget q 0 + j + k' + M,
}
# e: a call whose def gives back exactly its arguments may stand for them; planted 5: any call with one argument
ID = "def i (b : Buf) : Buf := b\n"
P |= {
    'e01 the called def writes': 'def w (b : Buf) : Buf := bset b 0 9\ndef h (b : Buf) : UInt64 := let (p, k) := (w b, bsize b); bget p 0 * 10 + bget b 0 + k\n' + G + 'h b' + M,
    'e02 the called def grows its list': 'def w (b : Buf) : Buf := bpush b 9\ndef h (b : Buf) : UInt64 := let (p, k) := (w b, bsize b); bsize p * 10 + bsize b + k\n' + G + 'h b' + M,
    'e03 the called def writes, in a field': O + 'def w (b : Buf) : Buf := bset b 0 9\ndef h (b : Buf) : UInt64 := let q : O := ⟨w b, 1⟩; bget q.buf 0 * 10 + bget b 0\n' + G + 'h b' + M,
    'e04 an identity, the new name written': ID + 'def h (b : Buf) : UInt64 := let (p, k) := (i b, bsize b); let c := bset p 0 40; bget c 0 + bget b 0 + k\n' + G + 'h b' + M,
    'e05 an identity, the caller reads after a write': ID + 'def h (b : Buf) : UInt64 := let (p, k) := (i b, bsize b); let c := bset p 0 40; bget c 0 + k\n' + G + 'let x := h b; x + bget b 0' + M,
    'e06 an identity in both halves': ID + 'def h (b : Buf) : UInt64 := let (p, q) := (i b, i b); let c := bset p 0 40; bget c 0 + bget q 0\n' + G + 'h b' + M,
    'e07 the first of two lists comes back, the other is written': 'def f (b c : Buf) : Buf := b\ndef h (b : Buf) : UInt64 := let (p, k) := (f b (bset b 0 9), bsize b); bget p 0 + k\n' + G + 'h b' + M,
    'e08 an owned list through an identity, written beside it': ID + G + 'let (p, k) := (i b, bget (bset b 0 9) 0); bget p 0 * 10 + k' + M,
    'e09 an identity as an argument beside a write': ID + 'def r (b c : Buf) : UInt64 := bget b 0 * 10 + bget c 0\n' + G + 'r (i b) (bset b 0 9)' + M,
    'e10 an identity as a loop state, the old name kept': ID + 'def l : Nat → Buf → Buf → UInt64\n  | 0, b, c => bget b 0 * 10 + bget c 0\n  | n + 1, b, c => l n (bset (i b) 0 (bget c 0 + 7)) b\n' + G + 'let c := bpush bnew 2; l 3 b c' + M,
}
# the same through a structure written out: the earlier stages write each field as the call of an identity def
P |= {
    'w13 a structure written with field names': O + RD + 'def h (o : O) : UInt64 := let q : O := { buf := o.buf, n := 3 }; rdo q + rdo o\n' + G + 'h ⟨b, 1⟩' + M,
    'w14 a structure built by its constructor': O + RD + 'def h (o : O) : UInt64 := let q := O.mk o.buf 3; rdo q * 10 + rdo o\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'w15 a structure in a structure, written out': O + 'structure T where\n  o : O\n  k : UInt64\n' + RD + 'def h (o : O) : UInt64 := let t : T := ⟨⟨o.buf, 4⟩, 2⟩; rdo t.o * 10 + rdo o + t.k\n' + G + 'h ⟨b, 1⟩ + bget b 0' + M,
    'w16 one read-only list in both fields': W2 + 'def h (b : Buf) : UInt64 := let t : Two := ⟨b, b⟩; bget t.p 0 * 10 + bget t.q 0 + bget b 0\n' + G + 'h b' + M,
    'w17 a new list and a read-only one, the new one grown': W2 + 'def h (b : Buf) : UInt64 := let t : Two := { p := bpush bnew 4, q := b }; let c := bpush t.p 6; bsize c * 100 + bget c 0 * 10 + bget t.q 0\n' + G + 'h b + bget b 0' + M,
    'w18 a new structure as the state of a loop': O + RD + 'def l : Nat → O → UInt64 → UInt64\n  | 0, o, t => t + rdo o\n  | n + 1, o, t => let q : O := ⟨o.buf, o.n + 1⟩; l n q (t + rdo o)\n' + G + 'l 3 ⟨b, 1⟩ 0 + bget b 0' + M,
    'w19 an owned list written on its way into a structure': O + 'def h (b : Buf) : O := let q : O := ⟨bset b 0 8, 3⟩; { q with n := bget q.buf 0 }\n' + G + 'let r := h b; r.n * 10 + bget r.buf 0' + M,
    'w20 a structure written out from an Option': O + RD + 'def h (o : Option O) : UInt64 := match o with | some p => let q : O := ⟨p.buf, 3⟩; rdo q * 10 + rdo p | none => 3\n' + G + 'h (some ⟨b, 1⟩)' + M,
    'w21 a list and a read of it in one structure': O + G + 'let q : O := ⟨b, bget b 0⟩; q.n * 10 + bget q.buf 0' + M,
    'w22 an owned structure rebuilt, the new one written': O + G + 'let q : O := ⟨b, 1⟩; let r : O := ⟨q.buf, 2⟩; let c := bset r.buf 0 9; bget c 0 * 10 + r.n' + M,
    'e11 a structure written out, the new one written': O + 'def h (o : O) : UInt64 := let q : O := ⟨o.buf, 3⟩; let c := bset q.buf 0 40; bget c 0 + bget o.buf 0\n' + G + 'h ⟨b, 1⟩' + M,
    'e12 a structure written out, the old one written': O + 'def h (o : O) : UInt64 := let q : O := ⟨o.buf, 3⟩; let c := bset o.buf 0 40; bget c 0 + bget q.buf 0\n' + G + 'h ⟨b, 1⟩' + M,
    'e13 written beside itself in a structure': O + G + 'let q : O := ⟨b, bget (bset b 0 9) 0⟩; q.n * 10 + bget q.buf 0' + M,
    'e14 an owned structure rebuilt, written, the old one read': O + G + 'let q : O := ⟨b, 1⟩; let r : O := ⟨q.buf, 2⟩; let c := bset r.buf 0 9; bget c 0 * 10 + bget q.buf 0' + M,
    'e15 a list and its written self in one structure': W2 + G + 'let t : Two := ⟨b, bset b 0 9⟩; bget t.p 0 * 10 + bget t.q 0' + M,
    'e16 one owned list in both fields': W2 + G + 'let t : Two := ⟨b, b⟩; let c := bset t.p 0 9; bget t.q 0 * 10 + bget c 0' + M,
    'e17 a structure around a read-only list given back': O + 'def h (o : O) : O := let q : O := ⟨o.buf, 3⟩; q\n' + G + 'let r := h ⟨b, 1⟩; let c := bset r.buf 0 9; bget c 0 * 10 + bget b 0' + M,
    'e18 an identity in an identity, the list written after': ID + O + G + 'let q : O := ⟨i (i b), 3⟩; let c := bset b 0 9; bget c 0 * 10 + bget q.buf 0' + M,
}
# z: a number where a list is needed, or a list where a number is needed; also from the default of a dead arm, which is a plain 0.  Lean refuses each of them, so nano must
DEAD = O + "def h (b : Buf) : %s := let q : Option O := none; match q with | none => %s | some r => %s\n" + G
P |= {
    'z01 a dead arm reads the number as a list': DEAD % ('UInt64', '1', 'bget r.n 0') + 'h b' + M,
    'z02 a dead arm gives the number as a list': DEAD % ('Buf', 'b', 'r.n') + 'let c := h b; bget c 0' + M,
    'z03 a dead arm adds to the list': DEAD % ('UInt64', '1', 'r.buf + 1') + 'h b' + M,
    'z04 a living arm gives the list as a number': O + 'def h (o : Option O) : UInt64 := match o with | none => 1 | some r => r.buf\n' + G + 'h (some ⟨b, 1⟩)' + M,
    'z05 a number for a list field': O + G + 'let o : O := ⟨a, 1⟩; bget o.buf 0' + M,
    'z06 a list for a number field': O + G + 'let o : O := ⟨b, b⟩; bget o.buf 0 + o.n' + M,
    'z07 with, a list for the number': O + 'def h (o : O) : UInt64 := let q : O := { o with n := o.buf }; q.n\n' + G + 'h ⟨b, 1⟩' + M,
    'z08 with, a number for the list': O + 'def h (o : O) : UInt64 := let q : O := { o with buf := o.n }; bget q.buf 0\n' + G + 'h ⟨b, 1⟩' + M,
    'z09 a list compared with a number': O + 'def h (o : O) : UInt64 := if o.buf < 3 then 1 else 2\n' + G + 'h ⟨b, 1⟩' + M,
    'z10 a list from a dead arm of an if as a number': 'def h (b : Buf) : UInt64 := if 1 < 0 then b else bget b 0\n' + G + 'h b' + M,
}
if __name__ == "__main__":
    for k, t in P.items(): open(f"{sys.argv[1]}/{k.replace(' ', '_')}", "w").write(t)
