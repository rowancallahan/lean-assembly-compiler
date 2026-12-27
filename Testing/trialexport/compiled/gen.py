
"""TRIAL: gen.py OUT.lean: writes PT.lean: nano's parser (Nano/Parser/Par1.lean) once more, on a binary tree instead of a list of 201,792 words, and for each def the proof that it
equals the original. Nothing here is trusted."""
import os, re, sys
R=os.path.dirname(os.path.abspath(__file__))+'/../../../'; t=open(R+'Nano/Parser/Par1.lean').read()
body=t[t.index('def y5 : Nat'):t.rindex('end C')]
D=re.split(r'(?m)^(?=def )',body)[1:]
defs=[]; 
for d in D:
    d=re.sub(r'(?m)^(--.*|/--?.*?-/)\s*$','',d,flags=0); d=re.sub(r'(?s)/-.*?-/','',d); n=re.match(r'def (\S+)',d)[1]; defs.append((n,d.rstrip()+'\n'))
sig=lambda d:d[:d.index(':=')] if re.match(r'def \S+ (\(|:[^\n]*:=)',d) else d[:d.index('\n')]
out=[]; lem=[]; prev=[]
for n,d in defs:
    s=d.split('\n')[0]
    if 'Buf' not in s: continue
    if n=='y5': continue
    if n=='y15': d='def y15 (h : Buf) : Buf := ⟨201792, .leaf⟩\n'
    out.append(d)
    if n=='y15': continue
    m=re.match(r'def \S+ : (.*)$',s)
    if m:   # equations: Nat → ..
        ty=[x.strip() for x in m[1].split('→')]; ps=[(f'p{i}',x) for i,x in enumerate(ty[1:-1])]; res=ty[-1]
        b=' '.join(f'({p} : {"PT.Buf" if x=="Buf" else x})' for p,x in ps); a=' '.join(f'(toL {p})' if x=='Buf' else p for p,x in ps); q=' '.join(p for p,_ in ps)
        L=f'C.{n} n {a}'; Rr=f'PT.{n} n {q}'; Rr=f'toL ({Rr})' if res=='Buf' else Rr
        lem.append(f'theorem {n}_h (n : Nat) {b} : {L} = {Rr} := by\n  induction n generalizing {q} with\n  | zero => simp only [C.{n}, PT.{n}, RULES]\n  | succ n ih => simp only [C.{n}, PT.{n}, ih, RULES]\n'.replace('RULES',', '.join(['bget_h','bset_h','bpush_h','bsize_h','bnew_h','ite_h']+[p+'_h' for p in prev if re.search(r'\b'+p+r'\b',d)])))
    else:
        g=re.findall(r'\(([^():]+) : ([^()]+)\)',s[:s.index(':=')] if ':=' in s else s); ps=[(p,x.strip()) for v,x in g for p in v.split()]; res=re.search(r'\) : (\w+) :=',s)[1]
        b=' '.join(f'({p} : {"PT.Buf" if x=="Buf" else x})' for p,x in ps); a=' '.join(f'(toL {p})' if x=='Buf' else p for p,x in ps); q=' '.join(p for p,_ in ps)
        L=f'C.{n} {a}'; Rr=f'PT.{n} {q}'; Rr=f'toL ({Rr})' if res=='Buf' else Rr
        lem.append(f'theorem {n}_h {b} : {L} = {Rr} := by\n  simp only [C.{n}, PT.{n}, RULES]\n'.replace('RULES',', '.join(['bget_h','bset_h','bpush_h','bsize_h','bnew_h','ite_h']+(['zeros_h'] if 'y15' in d else [])+[p+'_h' for p in prev if re.search(r'\b'+p+r'\b',d)])))
    prev.append(n)
open(sys.argv[1],'w').write('''import Nano.Parser.Par1
set_option linter.unusedVariables false
namespace PT
inductive Tr | leaf | node (l : Tr) (v : UInt64) (r : Tr)
def Tr.get : Tr → Nat → UInt64
  | .leaf, _ => 0
  | .node l v r, i => bif Nat.beq i 0 then v else bif Nat.beq (i % 2) 1 then l.get (i / 2) else r.get (i / 2 - 1)
def Tr.set : Nat → Tr → Nat → UInt64 → Tr
  | 0, t, _, _ => t
  | f + 1, .leaf, i, w => bif Nat.beq i 0 then .node .leaf w .leaf else bif Nat.beq (i % 2) 1 then .node (set f .leaf (i / 2) w) 0 .leaf else .node .leaf 0 (set f .leaf (i / 2 - 1) w)
  | f + 1, .node l v r, i, w => bif Nat.beq i 0 then .node l w r else bif Nat.beq (i % 2) 1 then .node (set f l (i / 2) w) v r else .node l v (set f r (i / 2 - 1) w)
structure Buf where
  n : Nat
  t : Tr
def bnew : Buf := ⟨0, .leaf⟩
def bsize (b : Buf) : UInt64 := UInt64.ofNat b.n
def bget (b : Buf) (i : UInt64) : UInt64 := bif Nat.blt i.toNat b.n then b.t.get i.toNat else 0
def bset (b : Buf) (i v : UInt64) : Buf := bif Nat.blt i.toNat b.n then ⟨b.n, b.t.set (i.toNat + 1) i.toNat v⟩ else b
def bpush (b : Buf) (v : UInt64) : Buf := ⟨b.n + 1, b.t.set (b.n + 1) b.n v⟩
def ofL (l : List UInt64) : Buf := l.foldl bpush bnew
def toL (b : Buf) : List UInt64 := (List.range b.n).map b.t.get
open C
'''+'\n'.join(out)+'''
theorem Tr.get_set : ∀ (f : Nat) (t : Tr) (i j : Nat) (w : UInt64), i < f → (t.set f i w).get j = if j = i then w else t.get j := by
  intro f; induction f with
  | zero => intro _ _ _ _ h; omega
  | succ f ih =>
    intro t i j w h
    have key : ∀ (l r : Tr) (v : UInt64), (bif Nat.beq i 0 then Tr.node l w r else bif Nat.beq (i % 2) 1 then .node (set f l (i / 2) w) v r else .node l v (set f r (i / 2 - 1) w)).get j =
        if j = i then w else (Tr.node l v r).get j := by
      intro l r v
      by_cases h0 : i = 0
      · subst h0; by_cases j0 : j = 0 <;> simp [Tr.get, cond_eq_ite, j0]
      · by_cases h1 : i % 2 = 1
        · by_cases j0 : j = 0
          · subst j0; simp [Tr.get, cond_eq_ite, h0, h1, Ne.symm h0]
          · by_cases j1 : j % 2 = 1
            · simp only [cond_eq_ite, Nat.beq_eq, h0, h1, if_true, if_false, Tr.get, j0, j1]; rw [ih _ _ _ _ (by omega)]
              by_cases e : j = i
              · simp [e]
              · rw [if_neg e, if_neg (by omega)]
            · have e : ¬ j = i := by intro e; subst e; exact j1 h1
              simp [cond_eq_ite, h0, h1, Tr.get, j0, j1, e]
        · by_cases j0 : j = 0
          · subst j0; simp [Tr.get, cond_eq_ite, h0, h1, Ne.symm h0]
          · by_cases j1 : j % 2 = 1
            · have e : ¬ j = i := by intro e; subst e; exact h1 j1
              simp [cond_eq_ite, h0, h1, Tr.get, j0, j1, e]
            · simp only [cond_eq_ite, Nat.beq_eq, h0, h1, if_true, if_false, Tr.get, j0, j1]; rw [ih _ _ _ _ (by omega)]
              by_cases e : j = i
              · simp [e]
              · rw [if_neg e, if_neg (by omega)]
    cases t with
    | node l v r => exact key l r v
    | leaf =>
      have := key .leaf .leaf 0
      have z : (Tr.node .leaf 0 .leaf).get j = Tr.leaf.get j := by simp only [Tr.get, cond_eq_ite]; split <;> (try split) <;> rfl
      rw [z] at this; exact this
theorem bsize_h (b : Buf) : _root_.bsize (toL b) = bsize b := by simp [_root_.bsize, bsize, toL]
theorem bget_h (b : Buf) (i : UInt64) : _root_.bget (toL b) i = bget b i := by
  simp only [_root_.bget, bget, toL, cond_eq_ite, Nat.blt_eq]
  by_cases h : i.toNat < b.n <;> simp [h, List.getD_eq_getElem?_getD]
theorem bset_h (b : Buf) (i v : UInt64) : _root_.bset (toL b) i v = toL (bset b i v) := by
  simp only [_root_.bset, bset, cond_eq_ite, Nat.blt_eq]
  by_cases h : i.toNat < b.n
  · simp only [h, if_true, toL]
    apply List.ext_getElem (by simp)
    intro j h1 h2; simp only [List.getElem_set, List.getElem_map, List.getElem_range, Tr.get_set _ _ _ _ _ (Nat.lt_succ_self _)]
    by_cases e : i.toNat = j
    · simp [e]
    · simp [e, Ne.symm e]
  · simp only [h, if_false]; apply List.set_eq_of_length_le; simp [toL]; omega
theorem bpush_h (b : Buf) (v : UInt64) : _root_.bpush (toL b) v = toL (bpush b v) := by
  simp only [_root_.bpush, bpush, toL, List.range_succ, List.map_append, List.map_cons, List.map_nil, Tr.get_set _ _ _ _ _ (Nat.lt_succ_self _), if_true]
  congr 1; apply List.map_congr_left; intro a h; have := List.mem_range.1 h; rw [Tr.get_set _ _ _ _ _ (Nat.lt_succ_self _), if_neg (by omega)]
theorem bnew_h : _root_.bnew = toL bnew := rfl
theorem ite_h (c : Prop) [Decidable c] (a b : Buf) : (if c then toL a else toL b) = toL (if c then a else b) := by split <;> rfl
theorem y5_eq (n : Nat) (h : List UInt64) : C.y5 n h = h ++ List.replicate n 0 := by
  induction n generalizing h with
  | zero => simp [C.y5]
  | succ n ih => simp [C.y5, ih, _root_.bpush, List.replicate_succ]
theorem zeros_h : C.y15 (toL bnew) = toL (y15 bnew) := by
  rw [C.y15, y5_eq]; simp only [toL, y15, bnew, List.range_zero, List.map_nil, List.nil_append]
  exact (List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range], by intro b h; obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; rfl⟩).symm
'''+'\n'.join(lem)+'end PT\n')
print(len(out),len(lem))
