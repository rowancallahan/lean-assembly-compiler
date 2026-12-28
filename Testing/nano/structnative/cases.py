"""Testing/nano/struct/cases.py: structure programs for struct_check.py.
ACCEPT: (name, source, inputs): nano must accept, Lean must accept, and Lean's `m` on the original and on the lowered
text must agree on every input.  PROBE: (name, source): any verdict, but nano-accepts => Lean-accepts (nano stays a
subset of Lean); `must`: the verdict nano is expected to give (R = reject)."""
P = "structure P where\n  x : UInt64\n  y : UInt64\n"
Q = "structure Q where\n  a : UInt64\n  b : UInt64\n"
W = "structure W where\n  v : UInt64\n"
M = "def m (x : List UInt8) : List UInt8 := []\n"
IN = [[], [1], [3, 4], [200, 100, 7], [0, 0, 0, 0], [9, 8, 7, 6, 5]]

ACCEPT = [
("basic", P + """def swap (p : P) : P := { x := p.y, y := p.x }
def add (p : P) : UInt64 := p.x + p.y
def mk3 (a : UInt64) : P := ⟨a, a + 1⟩
def upd (p : P) : P := { p with y := 7 }
def m (x : List UInt8) : List UInt8 :=
  let p := P.mk (rd x 0) (rd x 1);
  let q := swap p;
  put (put (put [] (add (upd q))) q.x) (mk3 (rd x 2)).y
""", IN),
("nested", P + """structure Q where
  p : P
  z : UInt64
  w : UInt64
def f (q : Q) : Q := { q with p := { q.p with x := q.z }, w := q.p.y * 2 }
def g (a : UInt64) : Q := ⟨⟨a, 2⟩, 3, a + 4⟩
def h (q : Q) : UInt64 := q.p.x + q.p.y * 3 + q.z * 5 + q.w * 7
def m (x : List UInt8) : List UInt8 := put (put [] (h (f (g (rd x 0))))) (f (g (len x))).p.x
""", IN),
("onefield", W + """def inc (w : W) : W := ⟨w.v + 1⟩
def get (w : W) : UInt64 := W.v w
def set (w : W) (a : UInt64) : W := { w with v := a }
def m (x : List UInt8) : List UInt8 := put (put [] (get (inc (W.mk (rd x 0))))) (set { v := 5 } (rd x 1)).v
""", IN),
("loopstate", P + """def step : Nat → P → P
  | 0, p => p
  | n + 1, p => step n { p with x := p.x + p.y, y := p.x }
def cnt : Nat → List UInt8 → UInt64 → P → P
  | 0, x, i, p => p
  | n + 1, x, i, p => if i < len x then cnt n x (i + 1) ⟨p.x + rd x i, p.y + 1⟩ else p
def m (x : List UInt8) : List UInt8 :=
  let p := step 10 ⟨1, rd x 0⟩;
  let q := cnt (len' x) x 0 ⟨0, 0⟩;
  put (put (put (put [] p.x) p.y) q.x) q.y
""", IN),
("branches", P + """def swap (p : P) : P := ⟨p.y, p.x⟩
def ord (p : P) : P := if p.x < p.y then p else swap p
def z (p : P) : P :=
  match p.x with
  | 0 => p
  | 1 => { x := 1, y := 1 }
  | _ => ⟨0, p.y⟩
def m (x : List UInt8) : List UInt8 :=
  let p := ord ⟨rd x 0, rd x 1⟩;
  let q := z ⟨rd x 2, 9⟩;
  put (put (put (put [] p.x) p.y) q.x) q.y
""", IN),
("tuples", P + """def f (a : UInt64) : P × UInt64 := (⟨a, a * 2⟩, a + 1)
def g (t : P × UInt64) : UInt64 := let (p, k) := t; P.x p + P.y p + k
def m (x : List UInt8) : List UInt8 :=
  let (p, k) := f (rd x 0);
  put (put (put [] p.y) k) (g (p, 5))
""", IN),
("twosame", P + Q + """def pq (p : P) : Q := ⟨p.y, p.x⟩
def qp (q : Q) : P := { y := q.a, x := q.b }
def m (x : List UInt8) : List UInt8 := let p := qp (pq ⟨rd x 0, rd x 1⟩); put (put [] p.x) p.y
""", IN),
("g5", P + """def g : Nat → P → P
  | 0, p => p
  | n + 1, p => let q := g n p; ⟨q.y + 1, q.x⟩
def m (x : List UInt8) : List UInt8 := let p := g 5 ⟨rd x 0, rd x 1⟩; put (put [] p.x) p.y
""", IN),
("const", P + """def origin : P := ⟨3, 4⟩
def m (x : List UInt8) : List UInt8 := put (put [] origin.x) (origin.y + rd x 0)
""", IN),
("matchvar", P + """def f (a : UInt64) : P := ⟨a, a + 1⟩
def m (x : List UInt8) : List UInt8 :=
  match f (rd x 0) with
  | q => put (put [] q.x) q.y
""", IN),
("wide", """structure G where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
def u (g : G) : G := { g with a := g.e, e := g.a, c := g.b + g.d }
def s (g : G) : UInt64 := g.a + g.b * 2 + g.c * 3 + g.d * 4 + g.e * 5
def m (x : List UInt8) : List UInt8 := put (put [] (s (u ⟨rd x 0, rd x 1, rd x 2, rd x 3, rd x 4⟩))) (u (G.mk 1 2 3 4 5)).c
""", IN),
("comments", "-- a point\n" + P + """/- block -/
private def f (p : P) : UInt64 := p.x -- trailing
def m (x : List UInt8) : List UInt8 := put [] (f ⟨rd x 0, 0⟩)
""", IN),
("literals", P + """def f (p : P) : UInt64 := p.x + 1
def m (x : List UInt8) : List UInt8 :=
  let p := P.mk 1 2;
  let q := { p with x := 5 };
  put (put (put [] (f p)) q.x) (if p.x == 1 then q.y else 0)
""", IN),
]

PROBE = [
("r_list_out", "structure L where\n  o : List UInt8\ndef m (i : List UInt8) : L := ⟨put [] (rd i 0)⟩\n", "R"),   # `m` has not nano's type: a structure is no list
("r_list_main", "structure L where\n  o : List UInt8\ndef m (i : L) : L := ⟨put [] (rd i.o 0)⟩\n", "R"),
("r_list_main2", "structure L where\n  o : List UInt8\nstructure N where\n  l : L\ndef m (i : List UInt8) : N := ⟨⟨put [] (rd i 0)⟩⟩\n", "R"),
("r_same_shape", P + Q + "def f (p : P) : Q := p\n" + M, "R"),
("r_struct_as_pair", P + "def f (p : P) : UInt64 × UInt64 := p\n" + M, "R"),
("r_pair_as_struct", P + "def f (p : UInt64 × UInt64) : P := p\n" + M, "R"),
("r_one_as_word", W + "def f (w : W) : UInt64 := w\n" + M, "R"),
("r_word_as_one", W + "def f (a : UInt64) : W := a\n" + M, "R"),
("r_one_plus", W + "def f (w : W) : UInt64 := w + 1\n" + M, "R"),
("r_one_cond", W + "def f (w : W) : UInt64 := if w < 3 then 1 else 2\n" + M, "R"),
("r_one_cond_eq", W + "def f (w : W) : UInt64 := if w == w then 1 else 2\n" + M, "R"),
("r_one_match", W + "def f (w : W) : UInt64 :=\n  match w with\n  | 0 => 1\n  | _ => 2\n" + M, "R"),
("r_one_prim", W + "def m (x : List UInt8) : List UInt8 := put [] (W.mk 1)\n", "R"),
("r_wrong_field", P + Q + "def f (q : Q) : UInt64 := q.x\n" + M, "R"),
("r_pairlet_struct", P + "def f (p : P) : UInt64 := let (a, b) := p; a\n" + M, "R"),
("r_anon_noexp", P + "def f (a : UInt64) : UInt64 := let p := ⟨a, a⟩; 1\n" + M, "R"),
("r_inst_noexp", P + "def f (a : UInt64) : UInt64 := let p := { x := a, y := a }; 1\n" + M, "R"),
("r_missing", P + "def f (a : UInt64) : P := { x := a }\n" + M, "R"),
("r_dupfield", P + "def f (a : UInt64) : P := { x := a, x := a, y := a }\n" + M, "R"),
("r_unknownfield", P + "def f (a : UInt64) : P := { x := a, y := a, z := a }\n" + M, "R"),
("r_anon3", P + "def f (a : UInt64) : P := ⟨a, a, a⟩\n" + M, "R"),
("r_anon1", P + "def f (a : UInt64) : P := ⟨a⟩\n" + M, "R"),
("r_mk1", P + "def f (a : UInt64) : P := P.mk a\n" + M, "R"),
("r_mk3", P + "def f (a : UInt64) : P := P.mk a a a\n" + M, "R"),
("r_arg_nominal", P + Q + "def g (q : Q) : UInt64 := q.a\ndef f (p : P) : UInt64 := g p\n" + M, "R"),
("r_dot_space1", P + "def f (p : P) : UInt64 := p .x\n" + M, "R"),
("r_dot_space2", P + "def f (p : P) : UInt64 := p. x\n" + M, "R"),
("r_dot_num", P + "def f (p : P) : UInt64 := p.1\n" + M, "R"),
("r_fields_one_line", "structure P where\n  x : UInt64  y : UInt64\n" + M, "R"),
("r_fields_cols", "structure P where\n  x : UInt64\n    y : UInt64\n" + M, "R"),
("r_fields_cols2", "structure P where\n    x : UInt64\n  y : UInt64\n" + M, "R"),
("p_fields_col0", "structure P where\nx : UInt64\ny : UInt64\n" + M, None),
("p_field_same_line", "structure P where x : UInt64\n" + M, None),
("p_field_same_line2", "structure P where x : UInt64\n                  y : UInt64\ndef f (p : P) : UInt64 := p.y\n" + M, None),
("p_semicolon", "structure P where x : UInt64; y : UInt64\n" + M, None),
("r_recursive", "structure R where\n  r : R\n" + M, "R"),
("r_unknown_ty", "structure R where\n  r : S\n" + M, "R"),
("r_dup_fieldname", "structure R where\n  r : UInt64\n  r : UInt64\n" + M, "R"),
("r_dup_struct", P + P + M, "R"),
("r_struct_def_clash", "def P : UInt64 := 1\n" + P + M, "R"),
("r_def_struct_clash", P + "def P : UInt64 := 1\n" + M, "R"),
("p_var_named_struct", P + "def f (P : UInt64) : UInt64 := P\n" + M, None),
("r_use_before", "def f (p : P) : UInt64 := p.x\n" + P + M, "R"),
("r_branch_mismatch", P + Q + "def f (p : P) (q : Q) : P := if p.x < 1 then p else q\n" + M, "R"),
("r_tuple_comp", P + Q + "def f (p : P) (q : Q) : P × P := (p, q)\n" + M, "R"),
("r_field_mk", "structure R where\n  mk : UInt64\n" + M, "R"),
("r_with_unknown", P + "def f (p : P) : P := { p with z := 1 }\n" + M, "R"),
("p_with_empty", P + "def f (p : P) : P := { p with }\n" + M, None),
("r_with_wrong", P + Q + "def f (q : Q) : P := { q with a := 1 }\n" + M, "R"),
("r_struct_eq", P + "def f (p : P) : UInt64 := if p == p then 1 else 2\n" + M, "R"),
("r_state_nominal", P + Q + "def g : Nat → P → UInt64\n  | 0, p => p.x\n  | n + 1, p => g n (Q.mk 1 2)\n" + M, "R"),
("r_mk_noargs", P + "def f (a : UInt64) : UInt64 := let k := P.mk; a\n" + M, "R"),
("r_proj_scalar", P + "def f (p : P) : UInt64 := p.x.y\n" + M, "R"),
("p_anon_prod", "structure P where\n  x : UInt64\ndef f (a : UInt64) : UInt64 × UInt64 := ⟨a, a⟩\n" + M, None),
("r_lit_struct", W + "def f (a : UInt64) : W := 5\n" + M, "R"),
("r_field_lit_nat", P + "def g : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => g n a\ndef f (p : P) : UInt64 := g p.x 1\n" + M, "R"),
("r_field_buf", "structure R where\n  b : Buf\n" + M, "R"),
("p_field_pair", "structure R where\n  b : UInt64 × UInt64\n" + M, None),
("p_struct_after_def", "def k : UInt64 := 1\n" + P + "def f (p : P) : UInt64 := p.x + k\n" + M, None),
("p_arg_brace", P + "def g (p : P) : UInt64 := p.x\ndef f (a : UInt64) : UInt64 := g { x := a, y := a }\n" + M, None),
("p_arg_anon", P + "def g (p : P) : UInt64 := p.x\ndef f (a : UInt64) : UInt64 := g ⟨a, a⟩\n" + M, None),
("p_paren_proj", P + "def g (a : UInt64) : P := ⟨a, a⟩\ndef f (a : UInt64) : UInt64 := (g a).y\n" + M, None),
("p_tuple_exp", P + "def f (a : UInt64) : P × UInt64 := (⟨a, a⟩, 3)\n" + M, None),
("p_let_anon_later", P + "def g (p : P) : UInt64 := p.x\ndef f (a : UInt64) : UInt64 := let p := ⟨a, a⟩; g p\n" + M, None),
("p_brace_touch", P + "def g (p : P) : UInt64 := p.x\ndef f (a : UInt64) : UInt64 := g{ x := a, y := a }\n" + M, None),
("p_arg_col", P + "def g (p : P) (b : UInt64) : UInt64 := p.x\ndef f (a : UInt64) : UInt64 :=\n  g ⟨a, a⟩\n a\n" + M, None),
("p_brace_multiline", P + "def f (a : UInt64) : P :=\n  { x := a,\n    y := a }\n" + M, None),
("p_brace_multiline2", P + "def f (a : UInt64) : P :=\n  { x := a,\ny := a }\n" + M, None),
("p_namespace", "namespace N1\n" + P + "def f (p : P) : UInt64 := p.x\n" + M + "end N1\n", None),
("p_field_kw", "structure R where\n  len : UInt64\n" + M, None),
("p_field_named_x", "structure R where\n  x : UInt64\ndef m (x : List UInt8) : List UInt8 := put [] (R.mk 3).x\n", None),
("p_lit_field_let", P + "def f (a : UInt64) : UInt64 := let p := P.mk 1 2; p.x\n" + M, None),
("p_with_two", P + "def f (p : P) : P := { p with y := 1, x := 2 }\n" + M, None),
("r_with_dup", P + "def f (p : P) : P := { p with y := 1, y := 2 }\n" + M, "R"),
("r_generated_name", P + "def f (p : P) : UInt64 := s_g0_0 p\n" + M, "R"),
("p_s_names", P + "def s_m0 (p : P) : UInt64 := p.x\ndef f (s_p : P) : UInt64 := s_m0 s_p + s_p.y\n" + M, None),
("p_brace_ml3", P + "def f (a : UInt64) : P :=\n  {   x := a,\n    y := a }\n" + M, None),
("p_brace_ml4", P + "def f (a : UInt64) : P :=\n  {\n    x := a,\n    y := a }\n" + M, None),
("p_brace_ml5", P + "def f (a : UInt64) : P :=\n  {\n    x := a,\n      y := a }\n" + M, None),
("p_with_ml1", P + "def f (p : P) : P :=\n  { p with\n    x := 1,\n    y := 2 }\n" + M, None),
("p_with_ml2", P + "def f (p : P) : P :=\n  { p with\n    x := 1,\n  y := 2 }\n" + M, None),
("p_with_ml3", P + "def f (p : P) : P :=\n  { p with   x := 1,\n    y := 2 }\n" + M, None),
("p_brace_nested_ml", P + "structure Q where\n  p : P\n  z : UInt64\ndef f (a : UInt64) : Q :=\n  { p := { x := a,\n      y := a },\n    z := 1 }\n" + M, None),
("p_brace_nested_ml2", P + "structure Q where\n  p : P\n  z : UInt64\ndef f (a : UInt64) : Q :=\n  { p := { x := a,\n           y := a },\n    z := 1 }\n" + M, None),
("p_anon_ml", P + "def f (a : UInt64) : P :=\n  ⟨a,\na⟩\n" + M, None),
("p_anon_ml2", P + "def g (p : P) (b : UInt64) : UInt64 := b\ndef f (a : UInt64) : UInt64 :=\n  g ⟨a,\na⟩ a\n" + M, None),
("p_mk_ml", P + "def f (a : UInt64) : P :=\n  P.mk a\n  a\n" + M, None),
("p_mk_ml2", P + "def f (a : UInt64) : P :=\n  P.mk a\na\n" + M, None),
("p_proj_arg", P + "def g (a b : UInt64) : UInt64 := a\ndef f (p : P) : UInt64 := g p.x p.y\n" + M, None),
("p_paren_dot", P + "def f (p : P) : UInt64 := (p).x\n" + M, None),
("r_mk_plus", P + "def f (p : P) : UInt64 := P.mk 1 2 + 1\n" + M, "R"),
("p_with_call", P + "def g (a : UInt64) : P := ⟨a, a⟩\ndef f (a : UInt64) : P := { g a with x := 1 }\n" + M, None),
("p_lit_fuel", P + "def g : Nat → UInt64 → UInt64\n  | 0, a => a\n  | n + 1, a => g n a\ndef f (a : UInt64) : UInt64 := let k := 5; let p := P.mk k 1; g k p.x\n" + M, None),
("p_lit_let_field", P + "def f (a : UInt64) : UInt64 := let k := 5; let p := P.mk k 1; p.x + k\n" + M, None),
("p_lit_let_anon", P + "def g (p : P) : UInt64 := p.x\ndef f (a : UInt64) : UInt64 := let k := 5; g ⟨k, k⟩\n" + M, None),
("p_if_lit_field", P + "def f (a : UInt64) : P := ⟨if a < 1 then 2 else 3, 4⟩\n" + M, None),
("p_match_field", P + "def f (a : UInt64) : P := { x := a, y := (match a with | 0 => 1 | _ => 2) }\n" + M, None),
("p_let_in_field", P + "def f (a : UInt64) : P := { x := (let b := a + 1; b), y := a }\n" + M, None),
("p_let_in_field2", P + "def f (a : UInt64) : P := { x := let b := a + 1; b, y := a }\n" + M, None),
("p_dot_after_brace", P + "def f (a : UInt64) : UInt64 := { x := a, y := a }.x\n" + M, None),
("p_proj_fn_struct", P + "def f (p : P) : UInt64 := P.x p + P.y p\n" + M, None),
("r_proj_fn_wrong", P + Q + "def f (q : Q) : UInt64 := P.x q\n" + M, "R"),
("p_shadow_field", P + "def f (p : P) (x : UInt64) : UInt64 := p.x + x\n" + M, None),
("p_struct_field_named_p", "structure P where\n  P : UInt64\n" + M, None),
("p_attr", P + "@[inline] def f (p : P) : UInt64 := p.x\n" + M, None),
("p_doc_struct", "/-- doc -/\n" + P + M, None),
("p_struct_same_line_def", "structure P where x : UInt64 def f (p : P) : UInt64 := p.x\n" + M, None),
("p_two_structs_line", "structure P where x : UInt64 structure Q where y : UInt64\n" + M, None),
("r_buf_field", P + "def f (a : UInt64) : UInt64 := let b := bpush bnew a; let q : P := ⟨b, a⟩; q.y\n" + M, "R"),
("r_buf_field_mk", P + "def f (a : UInt64) : UInt64 := let b := bpush bnew a; let q := P.mk b a; q.y\n" + M, "R"),
("r_pair_field", P + "def f (a : UInt64) : UInt64 := let b := (a, a); let q : P := ⟨b, a⟩; q.y\n" + M, "R"),
("r_buf_field_read", P + "def f (a : UInt64) : UInt64 := let b := bpush bnew a; let q : P := ⟨b, a⟩; bget q.x 0\n" + M, "R"),
("r_list_field", P + "def f (a : UInt64) : UInt64 := let q : P := ⟨put [] a, a⟩; q.y\n" + M, "R"),
]
