"""bufcases.py: programs for structures with `Buf` and `List UInt8` fields (design: Testing/notes/STRUCT_BUF.md): u_ ordinary uses, a_ an old version of a
structure used after an in-place write, t_ a value of the wrong type.  Today nano refuses all of them (its fields are `UInt64` or structures): `chk.run`
checks that nothing accepted differs from Lean.  Run build.sh first.  Test glue, proves nothing."""
O="structure Out where\n  buf : Buf\n  n : UInt64\n"
L="structure Txt where\n  o : List UInt8\n  k : UInt64\n"
T="structure Two where\n  a : Buf\n  b : Buf\n"
W="structure W where\n  buf : Buf\n"
WL="structure WL where\n  o : List UInt8\n"
N=O+"structure Nest where\n  out : Out\n  z : UInt64\n"
PU="def push (o : Out) (a : UInt64) : Out := { o with buf := bpush o.buf a, n := o.n + 1 }\n"
F=lambda e:f"def f (a : UInt64) : UInt64 := {e}\n"
M="def m (i : List UInt8) : List UInt8 := put [] (f (rd i 0))\n"
I="let o : Out := ⟨bpush bnew a, 1⟩; "
C=[
# --- ordinary uses
("u_push",O+PU+F(I+"let o := push o 7; bget o.buf 0 * 10 + bget o.buf 1 + o.n")+M),
("u_with_let",O+F(I+"let o : Out := { o with buf := bpush o.buf 9 }; bget o.buf 1 + o.n")+M),
("u_with_n",O+F(I+"let o : Out := { o with n := 5 }; bget o.buf 0 + o.n")+M),
("u_loop",O+PU+"def g : Nat → Out → Out\n  | 0, o => o\n  | k + 1, o => g k { o with buf := bpush o.buf o.n, n := o.n + 1 }\n"+F(I+"let o := g 9 o; bget o.buf 9 * 16 + o.n")+M),
("u_loop_call",O+PU+"def g : Nat → Out → Out\n  | 0, o => o\n  | k + 1, o => g k (push o o.n)\n"+F(I+"let o := g 9 o; bget o.buf 9 * 16 + o.n")+M),
("u_loop_match",O+"def g (j : Nat) (o : Out) : Out :=\n  match j with\n  | 0 => o\n  | k + 1 => if o.n < 5 then g k { o with n := o.n + 1 } else g k { o with buf := bset o.buf 0 o.n }\n"+F(I+"let o := g 9 o; bget o.buf 0 * 16 + o.n")+M),
("u_keep",O+"def id2 (o : Out) : Out := o\n"+F("let o := id2 ⟨bpush bnew a, 1⟩; bget o.buf 0")+M),
("u_set_n",O+"def sn (o : Out) (k : UInt64) : Out := { o with n := k }\n"+F(I+"let o := sn o 8; bget o.buf 0 + o.n")+M),
("u_read",O+"def rdo (o : Out) (j : UInt64) : UInt64 := if j < bsize o.buf then bget o.buf j else o.n\n"+F(I+"let x := rdo o 0; let y := rdo o 3; x * 2 + y")+M),
("u_read_push",O+PU+"def rdo (o : Out) (j : UInt64) : UInt64 := if j < bsize o.buf then bget o.buf j else o.n\n"+F(I+"let o := push o (rdo o 0); rdo o 1")+M),
("u_tuplecall",O+"def mk2 (b : Buf) (a : UInt64) : Buf × UInt64 := (bpush b a, a)\n"+F(I+"let (b, k) := mk2 o.buf 3; let o : Out := ⟨b, k⟩; bget o.buf 1 + o.n")+M),
("u_nest",N+F("let o : Nest := ⟨⟨bpush bnew a, 1⟩, 2⟩; let o : Nest := { o with out := { o.out with buf := bpush o.out.buf 4 } }; bget o.out.buf 1 + o.out.n + o.z")+M),
("u_nest2",N+"def s (o : Nest) : Nest := { o with out := ⟨bpush o.out.buf 4, o.z⟩ }\n"+F("let o := s ⟨⟨bpush bnew a, 1⟩, 2⟩; bget o.out.buf 1 + o.out.n + o.z")+M),
("u_two",T+F("let t : Two := ⟨bpush bnew a, bpush bnew 3⟩; let t : Two := { t with a := bpush t.a (bget t.b 0) }; bget t.a 1 + bget t.b 0")+M),
("u_two_swap",T+"def sw (t : Two) : Two := ⟨t.b, t.a⟩\n"+F("let t := sw ⟨bpush bnew a, bpush bnew 3⟩; bget t.a 0 * 10 + bget t.b 0")+M),
("u_match",O+F(I+"match o with | ⟨b, k⟩ => let b := bpush b k; bget b 1 + k")+M),
("u_proj",O+PU+F(I+"(push o 4).n + a")+M),
("u_projbuf",O+PU+F(I+"bget (push o 4).buf 1 + a")+M),
("u_out",L+"def w (t : Txt) (a : UInt64) : Txt := { t with o := put t.o a, k := t.k + 1 }\ndef m (i : List UInt8) : List UInt8 := let t := w (w ⟨[], 0⟩ (rd i 0)) 300; put t.o t.k\n"),
("u_outloop",L+"def g : Nat → List UInt8 → Txt → Txt\n  | 0, i, t => t\n  | n + 1, i, t => g n i { t with o := put t.o (rd i t.k), k := t.k + 1 }\ndef m (i : List UInt8) : List UInt8 := let t := g (len' i) i ⟨[], 0⟩; t.o\n"),
("u_one",W+"def g (w : W) : W := ⟨bpush w.buf 3⟩\n"+F("let w := g ⟨bpush bnew a⟩; bget w.buf 1 + bget w.buf 0")+M),
("u_onelist",WL+"def g (w : WL) : WL := ⟨put w.o 3⟩\ndef m (i : List UInt8) : List UInt8 := let w := g ⟨[]⟩; w.o\n"),
("u_listfirst",WL+"def g (w : WL) (i : List UInt8) : WL := ⟨put w.o (rd i 0)⟩\ndef m (i : List UInt8) : List UInt8 := let w := g ⟨[]⟩ i; w.o\n"),
("u_mknew",O+F("let o := Out.mk bnew 3; let o : Out := { o with buf := bpush o.buf a }; bget o.buf 0 + o.n")+M),
("u_if",O+F(I+"let o : Out := if a < 3 then { o with buf := bpush o.buf 1 } else { o with n := 6 }; bsize o.buf * 10 + o.n")+M),
("u_ifelse_same",O+F(I+"let o : Out := if a < 3 then { o with buf := bpush o.buf 1 } else o; bsize o.buf * 10 + o.n")+M),
("u_read_once",O+"def rdo (o : Out) (j : UInt64) : UInt64 := if j < bsize o.buf then bget o.buf j else o.n\n"+F(I+"rdo o 0 + 1")+M),
("u_read_fields",O+"def rdo (b : Buf) (n j : UInt64) : UInt64 := if j < bsize b then bget b j else n\n"+F(I+"let x := rdo o.buf o.n 0; let y := rdo o.buf o.n 3; x * 2 + y")+M),
("u_read_thread",O+"def rdo (o : Out) (j : UInt64) : UInt64 × Buf := (bget o.buf j, o.buf)\n"+F(I+"let (x, b) := rdo o 0; let o : Out := ⟨b, o.n⟩; let (y, b) := rdo o 0; x * 2 + y + bsize b")+M),
("u_pair_read",O+"def rdo (o : Buf × UInt64) (j : UInt64) : UInt64 := let (b, n) := o; if j < bsize b then bget b j else n\n"+F("let b := bpush bnew a; let x := rdo (b, 1) 0; let y := rdo (b, 1) 3; x * 2 + y")+M),
# --- aliasing: valid in Lean; nano must refuse or give Lean's value
("a_old_after_push",O+PU+F(I+"let p := push o 7; bsize o.buf * 10 + bsize p.buf")+M),
("a_old_after_with",O+F(I+"let p : Out := { o with buf := bpush o.buf 7 }; bsize o.buf * 10 + bsize p.buf")+M),
("a_set_old",O+F(I+"let p : Out := { o with buf := bset o.buf 0 99 }; bget o.buf 0 + bget p.buf 0")+M),
("a_with_twice",O+F(I+"let p : Out := { o with n := 1 }; let q : Out := { o with n := 2 }; bget p.buf 0 + bget q.buf 0 + q.n")+M),
("a_with_twice_set",O+F(I+"let p : Out := { o with n := 1 }; let q : Out := { o with buf := bset o.buf 0 77 }; bget p.buf 0 * 2 + bget q.buf 0")+M),
("a_copy_set",O+F(I+"let p := o; let q : Out := { p with buf := bset p.buf 0 55 }; bget o.buf 0 + bget q.buf 0")+M),
("a_copy_read",O+F(I+"let p := o; bget o.buf 0 + bget p.buf 0")+M),
("a_two_same",T+F("let b := bpush bnew a; let t : Two := ⟨b, b⟩; let u : Two := { t with a := bset t.a 0 50 }; bget u.a 0 + bget u.b 0")+M),
("a_two_same_read",T+F("let b := bpush bnew a; let t : Two := ⟨b, b⟩; bget t.a 0 + bget t.b 0")+M),
("a_two_cross",T+F("let t : Two := ⟨bpush bnew a, bpush bnew 3⟩; let u : Two := { t with a := t.b }; let v : Two := { u with b := bset u.b 0 9 }; bget v.a 0 * 10 + bget v.b 0")+M),
("a_two_call",T+"def g (t : Two) : UInt64 := let c := bset t.a 0 40; bget c 0 + bget t.b 0\n"+F("let b := bpush bnew a; g ⟨b, b⟩")+M),
("a_arg_twice",O+"def g (p q : Out) : UInt64 := let c := bset p.buf 0 40; bget c 0 + bget q.buf 0\n"+F(I+"g o o")+M),
("a_arg_twice_ro",O+"def g (p q : Out) : UInt64 := bget p.buf 0 + bget q.buf 0\n"+F(I+"g o o")+M),
("a_arg_field",O+"def g (p : Out) (b : Buf) : UInt64 := let c := bset p.buf 0 40; bget c 0 + bget b 0\n"+F(I+"g o o.buf")+M),
("a_loop_old",O+"def g : Nat → Out → UInt64 → UInt64\n  | 0, o, s => s\n  | k + 1, o, s => g k { o with buf := bset o.buf 0 (bget o.buf 0 + 1) } (s + bget o.buf 0)\n"+F(I+"g 4 o 0")+M),
("a_loop_two",O+"def g : Nat → Out → Out → UInt64\n  | 0, p, q => bget p.buf 0 * 10 + bget q.buf 0\n  | k + 1, p, q => g k q { p with buf := bset p.buf 0 (bget p.buf 0 + 1) }\n"+F(I+"g 3 o ⟨bpush bnew 2, 0⟩")+M),
("a_loop_dup",O+"def g : Nat → Out → Out → UInt64\n  | 0, p, q => bget p.buf 0 * 10 + bget q.buf 0\n  | k + 1, p, q => g k p { p with buf := bset p.buf 0 (bget p.buf 0 + 1) }\n"+F(I+"g 3 o ⟨bpush bnew 2, 0⟩")+M),
("a_index_after",O+F(I+"let p : Out := { o with buf := bset o.buf 0 (bsize (bpush o.buf 1)) }; bget p.buf 0")+M),
("a_n_from_buf",O+F(I+"let p : Out := { o with buf := bpush o.buf 1, n := bsize o.buf }; p.n * 10 + bsize p.buf")+M),
("a_n_first",O+F(I+"let p : Out := { buf := bpush o.buf 1, n := bsize o.buf }; p.n * 10 + bsize p.buf")+M),
("a_nest_inner",N+F("let o : Nest := ⟨⟨bpush bnew a, 1⟩, 2⟩; let i := o.out; let i : Out := { i with buf := bset i.buf 0 9 }; bget i.buf 0 + bget o.out.buf 0")+M),
("a_match_old",O+F(I+"match o with | ⟨b, k⟩ => let c := bset b 0 33; bget c 0 + bget o.buf 0")+M),
("a_projbuf_old",O+PU+F(I+"let c := (push o 4).buf; bsize c + bsize o.buf")+M),
("a_const",O+"def k0 : Out := ⟨bpush bnew 5, 1⟩\n"+F("let p := k0; let q : Out := { k0 with buf := bset p.buf 0 9 }; bget q.buf 0 + bget k0.buf 0")+M),
("a_const2",O+"def k0 : Out := ⟨bpush bnew 5, 1⟩\n"+F("let p := k0; let c := bset p.buf 0 9; let q := k0; bget c 0 + bget q.buf 0")+M),
("a_ret_both",O+"def g (o : Out) : Out × UInt64 := (o, 1)\n"+F("a")+M),
("a_list_old",L+"def m (i : List UInt8) : List UInt8 := let t : Txt := ⟨put [] 1, 0⟩; let u : Txt := { t with o := put t.o 2 }; put t.o u.k\n"),
("a_list_two",L+"def m (i : List UInt8) : List UInt8 := let t : Txt := ⟨put [] 1, 0⟩; let u : Txt := { t with k := 7 }; let v := put u.o 9; put t.o 3\n"),
# --- types: Lean refuses
("t_swap",O+F("let o : Out := ⟨a, bnew⟩; a")+M),("t_word",O+F("let o : Out := ⟨a, a⟩; a")+M),("t_list",O+F("let o : Out := ⟨put [] a, a⟩; a")+M),("t_buf_in_list",L+F("let o : Txt := ⟨bpush bnew a, a⟩; a")+M),
("t_bnew_in_list",L+F("let o : Txt := ⟨bnew, a⟩; a")+M),("t_input",L+"def m (i : List UInt8) : List UInt8 := let t : Txt := ⟨i, 0⟩; put t.o 1\n"),("t_input2",L+"def g (t : Txt) : List UInt8 := t.o\ndef m (i : List UInt8) : List UInt8 := g ⟨i, 0⟩\n"),
("t_nil_buf",O+F("let o : Out := ⟨[], a⟩; bsize o.buf + 1")+M),("t_nil_bufarg",O+"def g (o : Out) : UInt64 := bsize o.buf + 1\n"+F("g ⟨[], a⟩")+M),("t_with",O+F(I+"let p : Out := { o with buf := o.n }; a")+M),("t_with2",O+F(I+"let p : Out := { o with n := o.buf }; a")+M),
("t_plus",O+F(I+"let p : Out := { o with buf := o.buf + 1 }; a")+M),("t_ifbuf",O+F(I+"if o.buf = o.buf then 1 else 2")+M),
("t_rdlist",L+"def m (i : List UInt8) : List UInt8 := let t : Txt := ⟨put [] 9, 0⟩; put [] (rd t.o 0)\n"),
("t_lenlist",L+"def m (i : List UInt8) : List UInt8 := let t : Txt := ⟨put [] 9, 0⟩; put [] (len' t.o)\n"),
]
if __name__ == "__main__":
    import chk; chk.OWN = True; chk.run(chk.S + "/bufcases", C, verbose=False)
