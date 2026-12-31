-- SPDX-License-Identifier: GPL-2.0-only
import ShowSame
import CallEnds
/-! # nano/next/step.lean: its state, what it asks for, and how it reads its state back -/
namespace Show
open Script (le4 eventB b4_eq)
open Brain (answer tell who nxt ce cp l4 w4 bODY rAW rES pAP sTA)
def lenOf (t : Text) : UInt64 := UInt64.ofNat t.length
/-- `page`: rows of a page of the last output; `sign`: 1 the typed line is not among the rows yet, 2 the script goes on in this line; `last`: the length of the last output, `top`: where its page begins; `stat`, `left`: of the pipeline that is shown just now; `line`: what is typed; `msgs`: the messages of that pipeline as rows; `grid`: the rows of the screen -/
structure St where
  (cols rows page sign : UInt8)
  (last top stat left : Nat)
  (line msgs grid : Text)
def St.head (t : St) : Text := t.cols :: t.rows :: t.page :: t.sign :: (le4 t.last ++ (le4 t.top ++ (le4 t.stat ++ le4 t.left)))
def St.tail (t : St) : Text := t.line ++ 0 :: (le4 t.msgs.length ++ (t.msgs ++ t.grid))
def St.bytes (t : St) : Text := t.head ++ t.tail
/-- bytes of all rows of the screen -/
def St.size (t : St) : Nat := t.rows.toNat * (2 * t.cols.toNat + 4)
/-- **what it asks for** -/
inductive Ask where
  | key (st : St) (q : Text)      -- a key; the last bytes of the state and of `q` are drawn before
  | script (st : St)              -- `shell` gets the typed line
  | forget (st : St)              -- `shell` forgets the lines that wait for more
  | look (st : St) (k : UInt8)    -- to see the last output, for another page
  | seen (st : St)                -- to see the output of the pipeline that ran
  | goOn (st : St) (stat more : Nat)      -- `shell` goes on, and gets the status and the work left; the output is kept as the last one
def Ask.st : Ask → St | .key st _ | .script st | .forget st | .look st _ | .seen st | .goOn st _ _ => st
def Ask.bytes : Ask → Text
  | .key st q => answer (nxt 7 0x1350000 (65536 + UInt64.ofNat st.size) (ce 38 0 (cp (bODY + (lenOf st.bytes + lenOf q - UInt64.ofNat st.size)) 0x1360000 (UInt64.ofNat st.size) (kept (lenOf st.bytes))))) (st.bytes ++ q)
  | .script st => answer (tell 53 5 0 0 (bODY + 20) (lenOf st.line) (kept (lenOf st.bytes))) st.bytes
  | .forget st => answer (tell 53 4 0 0 rAW 0 (kept (lenOf st.bytes))) st.bytes
  | .look st k => answer (tell 0 10 k.toUInt64 0 pAP (UInt64.ofNat st.last) (kept (lenOf st.bytes))) st.bytes
  | .seen st => answer (tell 0 9 0 0 rES (UInt64.ofNat st.last) (kept (lenOf st.bytes))) st.bytes
  | .goOn st s w => answer (tell 53 1 (UInt64.ofNat s) (UInt64.ofNat w) rAW 0 (cp rES pAP (UInt64.ofNat st.last) (kept (lenOf st.bytes)))) st.bytes
/-- what is drawn: the last bytes of its state and of `q`, as many as the screen has -/
def drawn (st : St) (q : Text) : Text := Step.last st.size (st.bytes ++ q)
/-- its state is not too long, its numbers fit -/
structure Fit (t : St) : Prop where
  c0 : 45 ≤ t.cols.toNat
  c1 : t.cols.toNat ≤ 253
  r0 : 6 ≤ t.rows.toNat
  z : t.size ≤ 60000
  last : t.last ≤ 900000
  top : t.top ≤ 900000
  stat : t.stat < 256
  left : t.left < 2 ^ 32
  line : Step.Typed t.line ∧ t.line.length ≤ 200
  msgs : t.msgs.length ≤ 60000
  grid : t.grid.length = t.size
/-- where everything is in what it gets: an event, its state, and `see`, what it wanted to see -/
structure Here (x : List UInt8) (k b : UInt8) (n : Nat) (t : St) (see : Text) (d g v : UInt64) : Prop where
  small : x.length < 2 ^ 32
  kind : rd x 0 = k.toUInt64
  byte : rd x 1 = b.toUInt64
  n : (l4 x 4).toNat = n
  cols : rd x 8 = t.cols.toUInt64
  rows : rd x 9 = t.rows.toUInt64
  page : rd x 10 = t.page.toUInt64
  sign : rd x 11 = t.sign.toUInt64
  last : (l4 x 12).toNat = t.last
  top : (l4 x 16).toNat = t.top
  stat : (l4 x 20).toNat = t.stat
  left : (l4 x 24).toNat = t.left
  all : Seg x 8 v t.bytes
  tail : Seg x 28 v t.tail
  line : Seg x 28 d t.line
  dd : argEnd (len' x) x 28 = d
  msgs : Seg x (d + 5) g t.msgs
  gg : d + 5 + l4 x (d + 1) = g
  grid : Seg x g v t.grid
  zz : (rd x 9 * (2 * rd x 8 + 4)).toNat = t.size
  vv : g + rd x 9 * (2 * rd x 8 + 4) = v
  see : Seg x v (len x) see
theorem head_len (t : St) : t.head.length = 20 := by simp [St.head, le4]
theorem size_le (t : St) (f : Fit t) : t.bytes.length ≤ 120300 := by
  have := f.line.2; have := f.msgs; have := f.grid; have := f.z; simp only [St.bytes, St.tail, List.length_append, head_len, List.length_cons, show (le4 t.msgs.length).length = 4 from rfl]; omega
theorem zero_typed {l : Text} (h : Step.Typed l) : (0 : UInt8) ∉ l := fun q => absurd (h 0 q).1 (by decide)
theorem here {k b : UInt8} {n : Nat} {t : St} {see : Text} (hn : n < 2 ^ 32) (f : Fit t) (hs : see.length ≤ 2 ^ 21) : ∃ d g v, Here (eventB k b n ++ (t.bytes ++ see)) k b n t see d g v := by
  have L := size_le t f
  have hx : (eventB k b n ++ (t.bytes ++ see)).length < 2 ^ 32 := by simp [eventB, le4]; omega
  generalize hX : eventB k b n ++ (t.bytes ++ see) = x at *
  have a0 : Seg x 0 (len x) (k :: b :: 0 :: 0 :: (le4 n ++ (t.cols :: t.rows :: t.page :: t.sign :: (le4 t.last ++ (le4 t.top ++ (le4 t.stat ++ (le4 t.left ++ (t.tail ++ see)))))))) := (Seg.all x hx).of_eq (by rw [← hX]; simp [eventB, St.bytes, St.head])
  obtain ⟨-, r0, a1, -⟩ := Seg.cons a0; obtain ⟨-, r1, a2, -⟩ := Seg.cons a1; obtain ⟨-, -, a3, -⟩ := Seg.cons a2; obtain ⟨-, -, a4, -⟩ := Seg.cons a3
  obtain ⟨n1, b1⟩ := b4_eq (show Seg x 4 _ _ from a4) hn
  have b1 : Seg x 8 (len x) _ := b1
  have B : Seg x 8 (len x) (t.bytes ++ see) := b1.of_eq (by simp [St.bytes, St.head])
  obtain ⟨-, r8, a9, -⟩ := Seg.cons b1; obtain ⟨-, r9, a10, -⟩ := Seg.cons a9; obtain ⟨-, r10, a11, -⟩ := Seg.cons a10; obtain ⟨-, r11, a12, -⟩ := Seg.cons a11
  have small : ∀ {k}, k ≤ 900000 → k < 2 ^ 32 := fun h => by omega
  obtain ⟨n2, b2⟩ := b4_eq (show Seg x 12 _ _ from a12) (small f.last)
  obtain ⟨n3, b3⟩ := b4_eq (show Seg x 16 _ _ from b2) (small f.top)
  obtain ⟨n4, b4'⟩ := b4_eq (show Seg x 20 _ _ from b3) (by have := f.stat; omega)
  obtain ⟨n5, b5⟩ := b4_eq (show Seg x 24 _ _ from b4') f.left
  have b5 : Seg x 28 (len x) (t.tail ++ see) := b5
  obtain ⟨v, t1, t2⟩ := b5.append
  obtain ⟨v', w1, w2⟩ := B.append
  have vv : v' = v := UInt64.toNat_inj.1 (by have := w2.le; have := t2.le; omega)
  subst vv
  obtain ⟨d, l1, l2⟩ := (t1.of_eq (show t.tail = t.line ++ 0 :: (le4 t.msgs.length ++ (t.msgs ++ t.grid)) from rfl)).append
  obtain ⟨-, z0, l3, -⟩ := Seg.cons l2
  have ml := f.msgs
  obtain ⟨n6, l4'⟩ := b4_eq l3 (by omega)
  have l5 : Seg x (d + 5) v' (t.msgs ++ t.grid) := by rw [show d + 5 = d + 1 + 4 by rw [UInt64.add_assoc]; rfl]; exact l4'
  obtain ⟨g, m1, m2⟩ := l5.append
  have q1 : argEnd (len' x) x 28 = d := argEnd_eq t.line (zero_typed f.line.1) _ x _ d l1 z0 l1.fuel
  have gg : d + 5 + l4 x (d + 1) = g := UInt64.toNat_inj.1 (by
    have e : (l4 x (d + 1)).toNat = t.msgs.length := n6
    have := m1.le; rw [UInt64.toNat_add, e]; omega)
  have c8 := t.cols.toNat_lt; have c9 := t.rows.toNat_lt
  have z1 : t.rows.toNat * (2 * t.cols.toNat + 4) ≤ 60000 := f.z
  have zz : (rd x 9 * (2 * rd x 8 + 4)).toNat = t.size := by
    rw [show rd x 9 = t.rows.toUInt64 from r9, show rd x 8 = t.cols.toUInt64 from r8, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]; unfold St.size; rw [show (2 * t.cols.toNat % 2 ^ 64 + 4) % 2 ^ 64 = 2 * t.cols.toNat + 4 by omega]; omega
  exact ⟨d, g, v', hx, r0, r1, n1, r8, r9, r10, r11, n2, n3, n4, n5, w1, t1, l1, q1, m1, gg, m2, zz, UInt64.toNat_inj.1 (by have := m2.le; rw [UInt64.toNat_add, zz]; have := f.grid; omega), t2⟩
end Show
