/- Nano/Parser/ParInvState: Layer 3 — the full machine ↔ Layer-2 invariant `Rep h ts st fs` (box C; box D builds on it).
`h` = Par1's heap, `ts` = the token words, `st : ParRun.St` and `fs : List ParRun.Frame` (TOP FIRST) = box B's abstract machine.
Every `St` field has its cells (see ParRun's header); frames ↔ task records (code, a, b) per constructor (`FrameArgs`).
Preservation lemmas have the shape `Rep h ts st (f :: fs) → bget (step h) 0 ≠ 0 → ∃ k st', stepF f st = some (k, st') ∧
Rep (step h) ts st' (k ++ fs)` (machine success ⇒ Layer-2 success, soundness direction only). -/
import Nano.Parser.ParInvOps
import Nano.Parser.ParInvHash
namespace ParInv
open C BufL ParSpec ParRun

/-- a Bool as the machine's 0/1 word -/
def b01 (b : Bool) : UInt64 := if b then 1 else 0

/-- the `a` word of a call task: a def row j, or `ly%cap + p` for prim p -/
def calleeW : Callee → UInt64
  | .df j => j.toUInt64
  | .pr p => (ly%cap + p).toUInt64

/-- the identifier token at `pos` spells `x` -/
def NameAt (h : Buf) (pos : UInt64) (x : List Nat) : Prop := ∃ nm, NameOK h pos nm ∧ nm.map UInt64.toNat = x

/-- a def's name at `pos`; the word before it is its `def`, 21 if the def has no input (`Mark.i0`) -/
def DefAt (h : Buf) (pos : UInt64) (x : List Nat) (u : Bool) : Prop :=
  NameAt h pos x ∧ (1 ≤ pos.toNat) ∧ bget h (d11 + (pos - 1)) = if u then 21 else 1

/-- the `a` / `b` words of a task record for each frame (the code is `Frame.code`) -/
def FrameArgs (h : Buf) (arena : List RN) : Frame → UInt64 → UInt64 → Prop
  | .expr m md, a, b => a.toNat = m ∧ b.toNat = md
  | .binLoop m, a, _ => a.toNat = m
  | .prim md, _, b => b.toNat = md
  | .rparen, _, _ => True
  | .mkBin op, a, _ => a.toNat = op
  | .ifCmp tl, _, b => b = b01 tl
  | .ifThen c tl, a, b => a.toNat = c ∧ b = b01 tl
  | .ifElse, _, _ => True
  | .mkIte c, a, _ => a.toNat = c
  | .letSemi x tl, a, b => NameAt h a x ∧ b = b01 tl
  | .letEnd s d, a, b => a = s.toUInt64 ∧ b.toNat = d
  | .parenClose, _, _ => True
  | .letStart tl, _, b => b = b01 tl
  | .mkPair, _, _ => True
  | .argAtom, _, _ => True
  | .args c k, a, b => a = calleeW c ∧ b.toNat = k
  | .mkCallN c d, a, b => a = calleeW c ∧ b.toNat = d
  | .selfArgs nt, a, _ => a = b01 nt
  | .argCheck c k, a, b => a = calleeW c ∧ b.toNat = k
  | .mkCall c n, a, b => a = calleeW c ∧ b.toNat = n
  | .letPairX tl, _, b => b = b01 tl
  | .letPairY x tl, a, b => NameAt h a x ∧ b = b01 tl
  | .stash x, a, _ => NameAt h a x
  | .letPairSemi y tl, a, b => NameAt h a y ∧ b = b01 tl
  | .mkCont f k, a, b => a.toNat = f ∧ b.toNat = k
  | .argName, _, _ => True
  | .defs, _, _ => True
  | .tyAtom, _, _ => True
  | .tyCross, _, _ => True
  | .tyPair l, a, _ => ShapeCode h a l
  | .binders, _, _ => True
  | .group s, a, _ => a.toNat = s
  | .assign i sz, a, b => a.toNat = i ∧ b.toNat = sz
  | .plainBody, _, _ => True
  | .afterColon, _, _ => True
  | .stateTy, _, _ => True
  | .armsStart, _, _ => True
  | .armBind stp i, a, b => a = b01 stp ∧ b.toNat = i
  | .zeroDone, _, _ => True
  | .cntArg, _, _ => True
  | .armCnt stp i, a, b => a = b01 stp ∧ b.toNat = i
  | .mkLoop, _, _ => True
  | .defEnd, _, _ => True
  | .flat n, a, _ => ∃ ids, RNRep h a n ids ∧ ∀ v ∈ ids, v.toNat < arena.length
  | .flatL ns, a, b => b.toNat = ns.length ∧ ∃ ids, KidsR h a ns ids ∧ ∀ v ∈ ids, v.toNat < arena.length
  | .defClose, _, _ => True
  | .tupRest, _, _ => True

/-- the task stack (count h[5], records of 3 words at d1 + 3i, bottom first) ↔ `fs` (TOP FIRST) -/
def TasksRep (h : Buf) (arena : List RN) (fs : List Frame) : Prop :=
  (bget h 5).toNat = fs.length ∧ fs.length ≤ 4096 ∧
  ∀ k (hk : k < fs.length), let t := taskAt h (fs.length - 1 - k)
    t.code = (fs[k]'hk).code.toUInt64 ∧ FrameArgs h arena (fs[k]'hk) t.a t.b

/-- binding table (count h[4], rows of 4 words at d9 + 4i): name position, slot, shape code (0 = untyped), input flag -/
def BindsRep (h : Buf) (bs : List Bd) : Prop :=
  (bget h 4).toNat = bs.length ∧ bs.length ≤ 1024 ∧
  ∀ i (hi : i < bs.length), let r := d9 + 4 * i.toUInt64; let bd := bs[i]'hi
    NameAt h (bget h r) bd.name ∧ bget h (r + 1) = bd.slot.toUInt64 ∧ ShOpt h (bget h (r + 2)) bd.sh ∧ bget h (r + 3) = b01 bd.inp

/-- def row j (8 words at d7 + 8j) ↔ `d`; parameter codes at d6 + start + i -/
structure RowRep (h : Buf) (j : Nat) (d : DefR) : Prop where
  /-- cell 0: the name position -/
  name : DefAt h (bget h (d7 + 8 * j.toUInt64)) d.name d.ni
  npw : bget h (d7 + 8 * j.toUInt64 + 1) = d.npw.toUInt64
  nni : (bget h (d7 + 8 * j.toUInt64 + 2)).toNat = d.nni
  /-- cell 3: the result shape code (0 = untyped) -/
  res : ShOpt h (bget h (d7 + 8 * j.toUInt64 + 3)) d.res
  /-- cell 4: the kind -/
  loop : (bget h (d7 + 8 * j.toUInt64 + 4)).toNat = d.kd
  /-- cell 6: the parameter count -/
  nparams : (bget h (d7 + 8 * j.toUInt64 + 6)).toNat = d.params.length
  /-- cell 5: the start of the parameter codes; the list fits the parameter area -/
  pfit : (bget h (d7 + 8 * j.toUInt64 + 5)).toNat + d.params.length ≤ ly%npar
  params : ∀ (i : Nat) (hi : i < d.params.length),
    ShapeCode h (bget h (d6 + bget h (d7 + 8 * j.toUInt64 + 5) + i.toUInt64)) (d.params[i]'hi)

def RowZero (h : Buf) (j : Nat) : Prop := ∀ k : UInt64, k.toNat < 8 → bget h (d7 + 8 * j.toUInt64 + k) = 0

/-- the shape table: h[26] rows allocated (≤ 8192); every row from h[26] on has a zero left cell, so no shape code refers to it -/
def ShRows (h : Buf) : Prop :=
  (bget h 26).toNat ≤ 8192 ∧ (∀ k : Nat, (bget h 26).toNat ≤ k → k < 8192 → bget h (d6 + d8 + 3 * k.toUInt64) = 0) ∧
  -- every allocated row decodes (v10 may return an existing row: its code must be a `ShapeCode`)
  ∀ k : Nat, k < (bget h 26).toNat → ∃ l r, ShapeCode h (bget h (d6 + d8 + 3 * k.toUInt64)) l ∧
    ShapeCode h (bget h (d6 + d8 + 3 * k.toUInt64 + 1)) r ∧
    bget h (d6 + d8 + 3 * k.toUInt64 + 2) = (l.width + r.width).toUInt64

/-- the def table: finished rows, the current row (inside a def) or a zero row (between defs), zero rows above; h[27] = next free
parameter cell, above every row's parameter list -/
structure DefTab (h : Buf) (defs : List DefR) (cur : DefR) (inDef : Bool) : Prop where
  /-- h[12]: the number of finished rows -/
  nDefs : (bget h 12).toNat = defs.length
  defsLe : defs.length ≤ ly%cap
  /-- h[27]: the next free parameter cell -/
  pfreeLe : (bget h 27).toNat ≤ ly%npar
  /-- every finished row, its parameter list below h[27] -/
  row : ∀ (j : Nat) (hj : j < defs.length), (RowRep h j (defs[j]'hj)) ∧
      ((bget h (d7 + 8 * j.toUInt64 + 5)).toNat + (defs[j]'hj).params.length ≤ (bget h 27).toNat)
  /-- the row after the finished ones: the current def (its parameter list ends at h[27]) inside a def, zero between defs -/
  curRow : if inDef then ((RowRep h defs.length cur) ∧
      ((bget h (d7 + 8 * defs.length.toUInt64 + 5)).toNat + cur.params.length = (bget h 27).toNat)) ∧ (defs.length < ly%cap)
    else defs.length < ly%cap → RowZero h defs.length
  /-- the finished rows' parameter lists end below the current def's: moving the counter's code inside the current list touches no other row -/
  below : inDef = true → ∀ (j : Nat) (hj : j < defs.length), (bget h (d7 + 8 * j.toUInt64 + 5)).toNat + (defs[j]'hj).params.length ≤
    (bget h (d7 + 8 * defs.length.toUInt64 + 5)).toNat
  zeroAbove : ∀ (j : Nat), defs.length < j → j < ly%cap → RowZero h j
  /-- the parameter cells from h[27] on are zero -/
  pfreeZero : ∀ (i : Nat), (bget h 27).toNat ≤ i → i < ly%npar → bget h (d6 + i.toUInt64) = 0
  shRows : ShRows h
  hashRows : HashRep h ((if inDef then defs ++ [cur] else defs).map DefR.name)

/-- the def table of a state: `DefTab` on the two `St` fields it reads (an update of any other field keeps it by `rfl`) -/
abbrev DefsRep (h : Buf) (st : St) (inDef : Bool) : Prop := DefTab h st.defs st.cur inDef

theorem v303_rep {h : Buf} {j : Nat} {d : DefR} (r : RowRep h j d) : v303 h j.toUInt64 = if d.ni then 1 else 0 := by
  unfold v303; rw [r.name.2.2]; cases d.ni <;> rfl

/-- the current row's flag, as `v304` and `v305` read it -/
theorem v303_cur {h : Buf} {defs : List DefR} {cur : DefR} (r : DefTab h defs cur true) : v303 h (bget h 12) = if cur.ni then 1 else 0 := by
  have := r.curRow; simp only [ite_true] at this
  rw [show bget h 12 = defs.length.toUInt64 by rw [← r.nDefs]; simp]; exact v303_rep this.1.1

theorem rows_names {s s' : St} (a : s.defs = s'.defs) (b : s.cur.name = s'.cur.name) :
    (rows s).map DefR.name = (rows s').map DefR.name := by simp [rows, a, b]

theorem DefsRep.hash {h : Buf} {st : St} {b : Bool} (r : DefsRep h st b) :
    HashRep h ((if b then rows st else st.defs).map DefR.name) := by
  exact r.hashRows

theorem DefsRep.len {h : Buf} {st : St} {b : Bool} (r : DefsRep h st b) :
    ((if b then rows st else st.defs).map DefR.name).length ≤ ly%cap := by
  have rl := r.defsLe; have rc := r.curRow
  cases b
  · simpa using rl
  · simp only [ite_true] at rc; simp [rows]; omega



/-- the emitted words follow the token sentinel 0 at the end of the heap -/
def OutRep (h : Buf) (ts : Buf) (out : List UInt64) : Prop :=
  h.length = ly%tok + ts.length + 1 + out.length ∧ h.drop (ly%tok + ts.length + 1) = out

def _root_.ParRun.Frame.isDefs : Frame → Bool
  | .defs => true
  | _ => false

/-- inside a def: no `defs` frame on the stack (between defs — top frame `defs` — the current row is still zero) -/
def inDefF (fs : List Frame) : Bool := fs.all fun f => !f.isDefs

/-- **the invariant**. A structure: read a component by its field name (`r.binds`) and build with named fields
(`{ tokens := …, … }`), never by position; a new `St` field or heap cell is then one new field here plus the lemmas
that build a `Rep`. `RepZ` (ParInvDefs) uses the same field names. -/
structure Rep (h : Buf) (ts : Buf) (st : St) (fs : List Frame) : Prop where
  /-- the token words sit in the heap -/
  tokens : TokensAt h ts
  tsLen : ts.length < 2 ^ 24
  /-- h[0]: 1 = running, 2 = accepted -/
  status : bget h 0 = (if st.acc then 2 else 1)
  /-- h[3]: the cursor -/
  toks : TokAt h (bget h 3) st.toks
  /-- h[11]: next fresh slot -/
  nx : bget h 11 = st.nx.toUInt64
  binds : BindsRep h st.binds
  defs : DefsRep h st (inDefF fs)
  arena : ArenaRep h st.arena st.vals
  /-- h[25]: the pending shape code -/
  ty : ∀ (s : Sh), st.ty = some s → ShapeCode h (bget h 25) s
  /-- h[29]: the stashed name -/
  stash : ∀ (x : List Nat), st.stash = some x → NameAt h (bget h 29) x
  /-- h[30] -/
  arm : bget h 30 = b01 st.arm
  /-- h[32] -/
  sslot : bget h 32 = st.sslot.toUInt64
  out : OutRep h ts st.out
  tasks : TasksRep h st.arena fs

end ParInv
