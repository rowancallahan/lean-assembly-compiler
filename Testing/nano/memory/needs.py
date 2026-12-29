"""needs.py DIR: ordinary programs that read one list in several places (n..) and the same shapes with a write (x..: must be refused).  All valid Lean."""
import sys
G='def g (a : UInt64) : UInt64 :=\n  '
M='\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0))\n'
O='structure O where\n  buf : Buf\n  n : UInt64\n'
RDO=O+'def rdo (o : O) (j : UInt64) : UInt64 := if j < bsize o.buf then bget o.buf j else o.n\n'
T='structure T where\n  p : Buf\n  q : Buf\n  k : UInt64\n'
SUM='inductive S where\n  | full (b : Buf) (n : UInt64)\n  | none (k : UInt64)\n'
B='let b := bpush (bpush bnew a) 5;\n  '
P={}
def n(k,s): assert k not in P; P[k]=s
# --- plain buffers, several readers
n('n01 one call, two readers','def f (b c : Buf) : UInt64 := bget b 0 + bget c 1\n'+G+B+'f b b + bget b 0'+M)
n('n02 two calls in one sum','def f (b : Buf) : UInt64 := bget b 0\n'+G+B+'f b + f b * bsize b'+M)
n('n03 list passed on three deep','def f (b : Buf) : UInt64 := bget b 0\ndef h (b : Buf) : UInt64 := f b + f b\ndef i (b : Buf) : UInt64 := h b + f b\n'+G+B+'i b + i b'+M)
n('n04 loop carries a read-only list','def l : Nat → Buf → UInt64 → UInt64\n  | 0, b, s => s\n  | n + 1, b, s => l n b (s + bget b 0)\n'+G+B+'l 3 b 0 + l 2 b (bsize b)'+M)
n('n05 loop in a loop, same list','def l : Nat → Buf → UInt64 → UInt64\n  | 0, b, s => s\n  | n + 1, b, s => l n b (s + bget b n.toUInt64)\n'.replace('n.toUInt64','0')+'def k : Nat → Buf → UInt64 → UInt64\n  | 0, b, s => s\n  | n + 1, b, s => k n b (s + l 3 b s)\n'+G+B+'k 3 b 1 + bget b 1'+M)
n('n06 loop: reads one, writes the other','def l : Nat → Buf → UInt64 → Buf → Buf\n  | 0, b, i, o => o\n  | n + 1, b, i, o => l n b (i + 1) (bpush o (bget b i))\n'+G+B+'let c := l 2 b 0 bnew;\n  let d := l 2 b 0 c;\n  bsize d + bget b 1'+M)
n('n07 a let names a parameter','def f (b : Buf) : UInt64 := let c := b; bget c 0 + bget b 1\n'+G+B+'f b + f b'+M)
n('n08 a let names an own list, both read',G+B+'let c := b;\n  bget c 0 + bget b 1'+M)
n('n09 own list lent by a let, then written',G+B+'let s := (let c := b; bget c 0 + bget b 1);\n  let d := bset b 0 s;\n  bget d 0'+M)
n('n10 choose a list with if, only read','def f (b c : Buf) (n : UInt64) : UInt64 := let d := if n < 4 then b else c; bget d 0 + bget d 1\n'+G+B+'let c := bpush bnew 9;\n  f b c a + f c b a'+M)
n('n11 choose a list as an argument','def h (b : Buf) : UInt64 := bget b 0 + bsize b\ndef f (b c : Buf) (n : UInt64) : UInt64 := h (if n < 4 then b else c)\n'+G+B+'let c := bpush bnew 9;\n  f b c a + f c b a'+M)
n('n12 a def picks a list, only read','def pick (b c : Buf) (n : UInt64) : Buf := if n < 4 then b else c\n'+G+B+'let c := bpush bnew 9;\n  bget (pick b c a) 0 + bget b 0'+M)
n('n13 swap of read-only states','def l : Nat → Buf → Buf → UInt64 → UInt64\n  | 0, b, c, s => s\n  | n + 1, b, c, s => l n c b (s * 3 + bget b 0)\n'+G+B+'let c := bpush bnew 9;\n  l 3 b c 0 + bget b 0 + bget c 0'+M)
n('n14 self call that is not last','def l : Nat → Buf → UInt64 → UInt64\n  | 0, b, i => 0\n  | n + 1, b, i => bget b i + l n b (i + 1)\n'+G+B+'l 2 b 0 + bget b 0'+M)
# --- pairs
n('n20 reader of a pair, twice','def f (p : Buf × UInt64) : UInt64 := let (b, k) := p; bget b k\n'+G+B+'f (b, 0) + f (b, 1)'+M)
n('n21 pair kept in a let, reader twice','def f (p : Buf × UInt64) : UInt64 := let (b, k) := p; bget b k\n'+G+B+'let k : UInt64 := 1;\n  let p := (b, k);\n  f p + f p'+M)
n('n22 a read-only name put in a new pair','def f (p : Buf × UInt64) : UInt64 := let (b, k) := p; bget b k\ndef h (b : Buf) : UInt64 := let k : UInt64 := 1; let p := (b, k); f p + f p\n'+G+B+'h b + h b'+M)
n('n23 loop carries a pair','def l : Nat → Buf × UInt64 → UInt64 → UInt64\n  | 0, p, s => s\n  | n + 1, p, s => let (b, k) := p; l n p (s + bget b k)\n'+G+B+'l 3 (b, 1) 0 + bget b 0'+M)
n('n24 loop changes the word of the pair','def l : Nat → Buf × UInt64 → UInt64 → UInt64\n  | 0, p, s => s\n  | n + 1, p, s => let (b, k) := p; l n (b, k + 1) (s + bget b k)\n'+G+B+'l 3 (b, 0) 0 + bget b 0'+M)
# --- structures
n('n30 reader of a structure, twice',RDO+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  rdo o 0 + rdo o 1'+M)
n('n31 reader passes it on',RDO+'def two (o : O) : UInt64 := rdo o 0 + rdo o 1\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  two o + rdo o 3'+M)
n('n32 read, then change',RDO+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  let s := rdo o 0;\n  let q : O := { o with buf := bpush o.buf s };\n  rdo q 1 + rdo q 2'+M)
n('n33 loop carries a structure',RDO+'def l : Nat → O → UInt64 → UInt64\n  | 0, o, s => s\n  | n + 1, o, s => l n o (s + rdo o 0)\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  l 3 o 0 + rdo o 0'+M)
n('n34 loop: the number changes, not the list',RDO+'def l : Nat → O → UInt64 → UInt64\n  | 0, o, s => s\n  | n + 1, o, s => l n { o with n := o.n + 1 } (s + rdo o 9)\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  l 3 o 0 + rdo o 0'+M)
n('n35 literal as an argument',RDO+G+B+'rdo { buf := b, n := 1 } 0 + rdo { buf := b, n := 2 } 9'+M)
n('n36 literal as an argument, angle brackets',RDO+G+B+'rdo ⟨b, 1⟩ 0 + rdo ⟨b, 2⟩ 9'+M)
n('n37 reader makes a changed copy to read',RDO+'def f (o : O) : UInt64 := let q : O := { o with n := 3 }; rdo q 9 + rdo o 9\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o + rdo o 0'+M)
n('n38 let names a structure with its type',RDO+'def f (o : O) : UInt64 := let q : O := o; rdo q 0 + rdo q 9\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o + rdo o 0'+M)
n('n39 let names a field',RDO+'def f (o : O) : UInt64 := let c := o.buf; bget c 0 + bsize c\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o + rdo o 0'+M)
n('n40 let names a field with its type',RDO+'def f (o : O) : UInt64 := let c : Buf := o.buf; bget c 0 + bsize c\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o + rdo o 0'+M)
n('n41 field passed on',RDO+'def h (b : Buf) : UInt64 := bget b 0 + bsize b\ndef f (o : O) : UInt64 := h o.buf + h o.buf\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o + f o'+M)
n('n42 table read, output written',T+'def l : Nat → T → T\n  | 0, t => t\n  | n + 1, t => l n { t with q := bpush t.q (bget t.p 0), k := t.k + 1 }\n'+G+'let t : T := { p := bpush bnew a, q := bnew, k := 0 };\n  let u := l 3 t;\n  bsize u.q + bget u.p 0'+M)
n('n43 structure in a structure',RDO+'structure W where\n  o : O\n  k : UInt64\ndef f (w : W) : UInt64 := rdo w.o 0 + rdo w.o w.k\n'+G+'let w : W := { o := { buf := bpush bnew a, n := 7 }, k := 2 };\n  f w + f w'+M)
n('n44 reader with two structures',RDO+'def f (o p : O) : UInt64 := rdo o 0 * 10 + rdo p 9\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o o + rdo o 0'+M)
n('n45 reader called on a call',RDO+'def mk (a : UInt64) : O := { buf := bpush bnew a, n := 7 }\n'+G+'rdo (mk a) 0 + rdo (mk a) 1'+M)
n('n46 choose a structure with if',RDO+'def f (o p : O) (k : UInt64) : UInt64 := rdo (if k < 4 then o else p) 0\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f o o a + rdo o 0'+M)
n('n47 output list in a structure','structure Out where\n  o : List UInt8\n  n : UInt64\ndef cnt (w : Out) : UInt64 := w.n + 1\n'+G+'let w : Out := { o := put [] a, n := 2 };\n  cnt w + cnt w'+M)
# --- Option and sums
n('n50 sum with a list, matched twice',SUM+'def f (s : S) : UInt64 := match s with | .full b n => bget b 0 + n | .none k => k\n'+G+'let s : S := .full (bpush bnew a) 3;\n  f s + f s'+M)
n('n51 loop carries a sum',SUM+'def f (s : S) : UInt64 := match s with | .full b n => bget b 0 + n | .none k => k\ndef l : Nat → S → UInt64 → UInt64\n  | 0, s, t => t\n  | n + 1, s, t => l n s (t + f s)\n'+G+'l 3 (.full (bpush bnew a) 3) 0'+M)
n('n52 read-only list next to an Option','def find : Nat → Buf → UInt64 → UInt64 → Option UInt64\n  | 0, b, k, i => none\n  | n + 1, b, k, i => if bget b i == k then some i else find n b k (i + 1)\n'+G+B+'let r : UInt64 := match find 2 b 5 0 with | some i => i | none => 9;\n  let s : UInt64 := match find 2 b 6 0 with | some i => i | none => 9;\n  r + s * bsize b'+M)
n('n53 Option of a structure with a list',RDO+'def f (o : Option O) : UInt64 := match o with | some p => rdo p 0 | none => 3\n'+G+'let o : O := { buf := bpush bnew a, n := 7 };\n  f (some o)'+M)
n('n54 a list in the arms of a match on words',SUM.split('inductive')[0]+'def f (b : Buf) (k : UInt64) : UInt64 := match k with | 0 => bget b 0 | 1 => bget b 1 | _ => bsize b\n'+G+B+'f b 0 + f b 1 + f b a'+M)
# --- Nat
n('n60 loop bound from the size','def l : Nat → Buf → UInt64 → UInt64 → UInt64\n  | 0, b, i, s => s\n  | n + 1, b, i, s => if i < bsize b then l n b (i + 1) (s + bget b i) else s\n'+G+B+'l 100 b 0 0 + l 5 b 1 0'+M)
n('n61 a Nat next to a list','def f (b : Buf) (n : Nat) : UInt64 := if n < 3 then bget b 0 else bget b 1\n'+G+B+'f b 2 + f b 5'+M)
if __name__=="__main__":
    for k,t in P.items(): open(f"{sys.argv[1]}/{k.replace(' ','_')}","w").write(t)
