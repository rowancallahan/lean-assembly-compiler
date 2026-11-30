/- Bridge.GenBuf: the buffer primitives `bnew`, `bsize`, `bget`, `bset`, `bpush` in the general theorem.

A buffer is the `List UInt64` literal `encBuf ws`. `Buf` and `List UInt64` are related by two type equations in
`eqs` (`(LU64C, Buf)`, `(Buf, LU64C)`); the conversions run at `List UInt64`. The stored equations are DENOTES-4's
TinyG ones (`bgetN_*`, `bsetN_*`, `length_*64`, `*_append64`) and five stated with `List UInt64` binders in
Testing/denotes_real/TinyH.lean (`bnew_L`, `bsize_L`, `bget_L`, `bset_L`, `bpush_L`); a buffer op's two sides infer
`Buf` / `List UInt64`, which `Thm.ok` accepts through the type equation. -/
import Bridge.GenIte
import Bridge.GenBits

namespace Bridge.GenBuf
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC succC)

universe w
variable {V : Type w} [SetTheory V]

/-! ## the encoding (moved from GenMain) -/

def LU64C : Expr := .app (.const (nm "List") [.zero]) u64C
def bufC : Expr := .const (nm "Buf") []
theorem trS_bf : trS .bf = bufC := by decide +kernel

def nilU : Expr := Engine.apps (.const (nm2 "List" "nil") [.zero]) [u64C]
def consU (a l : Expr) : Expr := Engine.apps (.const (nm2 "List" "cons") [.zero]) [u64C, a, l]
def wC (w : UInt64) : Expr := u64ofC (litC w.toNat)

def encBuf : List UInt64 → Expr
  | [] => nilU
  | w :: ws => consU (wC w) (encBuf ws)

theorem hty_encBuf : ∀ ws : List UInt64, HasTy NanoLDen.tab NanoLDen.eqs [] (encBuf ws) LU64C
  | [] => NanoLDen.ty0 (by decide +kernel)
  | w :: ws => HasTy.head (n := nm2 "List" "cons") (us := [.zero])
      (h := ⟨[AddOne.lu], [.sort (.succ AddOne.pu), .bvar 0, .app (.const (nm "List") [AddOne.pu]) (.bvar 1)], .app (.const (nm "List") [AddOne.pu]) (.bvar 2)⟩)
      (as := [u64C, _, encBuf ws]) (by decide +kernel) rfl
      (.cons NanoLDen.hty_u64C (.cons (NanoLDen.hty_u64of .lit) (.cons (hty_encBuf ws) .nil)))

/-- the encodings are typed at `Buf` through the type equation `List UInt64 ↦ Buf` (an `eqs` entry) -/
theorem henc_buf {tab : Tab} {eqs : List (Expr × Expr)} (htabE : ∀ n hd, NanoLDen.tab n = some hd → tab n = some hd)
    (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hbuf : (LU64C, trS .bf) ∈ eqs) (ws : List UInt64) :
    HasTy tab eqs [] (encBuf ws) (trS .bf) :=
  .conv (TabMono.hasTy_mono2 htabE heqsE (hty_encBuf ws)) hbuf

/-! ## heads, table, type equations -/

def lstU (l : Level) : Expr := .app (.const (nm "List") [l]) (.bvar 0)

def headsU : List (Name × Head) :=
  [(nm "bnew", ⟨[], [], bufC⟩), (nm "bsize", ⟨[], [bufC], u64C⟩), (nm "bget", ⟨[], [bufC, u64C], u64C⟩),
   (nm "bset", ⟨[], [bufC, u64C, u64C], bufC⟩), (nm "bpush", ⟨[], [bufC, u64C], bufC⟩),
   (nm "bgetN", ⟨[], [LU64C, natC], u64C⟩), (nm "bsetN", ⟨[], [LU64C, natC, u64C], LU64C⟩),
   (nm2 "List" "length", ⟨[lw], [.sort (.succ (.param lw)), lstU (.param lw)], natC⟩),
   (nm2 "HAppend" "hAppend", GenBits.hHead (nm "HAppend")),
   (nm "instHAppendOfAppend", GenBits.iHead (nm "Append") (nm "HAppend")),
   (nm2 "List" "instAppend", ⟨[AddOne.lu], [.sort (.succ AddOne.pu)], .app (.const (nm "Append") [AddOne.pu]) (lstU AddOne.pu)⟩)]

def tabU : Tab := fun n => match NanoLDen.tab n with | some h => some h | none => (GenIte.headsI ++ headsU).lookup n

theorem tabU_ext : ∀ n hd, NanoLDen.tab n = some hd → tabU n = some hd := fun n hd h => by simp [tabU, h]

def eqsU : List (Expr × Expr) := NanoLDen.eqs ++ [(LU64C, bufC), (bufC, LU64C)]

theorem eqsU_ext : ∀ p ∈ NanoLDen.eqs, p ∈ eqsU := fun _ h => List.mem_append_left _ h

/-- `eqsU ⊆ eqs` from the prelude's equations and the two `Buf` type equations -/
theorem heqsU_of {eqs : List (Expr × Expr)} (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hbuf : (LU64C, trS .bf) ∈ eqs)
    (hbuf2 : (trS .bf, LU64C) ∈ eqs) : ∀ p ∈ eqsU, p ∈ eqs := by
  intro p hp
  rw [trS_bf] at hbuf hbuf2
  simp only [eqsU, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with hp | rfl | rfl
  · exact heqsE p hp
  · exact hbuf
  · exact hbuf2

abbrev HU (e T : Expr) : Prop := HasTy tabU eqsU [] e T
theorem tyU {e T : Expr} (h : infer tabU eqsU [] 40 e = some T) : HU e T := infer_sound 40 _ _ h
/-- a typing by inference, run after the other arguments are known -/
macro "tyu" : term => `(by exact tyU rfl)
/-- a `Buf`-typed term at `List UInt64` -/
theorem toL {e : Expr} (h : HU e bufC) : HU e LU64C := .conv h (by simp [eqsU])

/-! ## stored equations -/

def lenU (x : Expr) : Expr := Engine.apps (.const (nm2 "List" "length") [.zero]) [u64C, x]
def appU (a b : Expr) : Expr := Engine.apps (.const (nm2 "HAppend" "hAppend") [.zero, .zero, .zero])
  [LU64C, LU64C, LU64C, Engine.apps (.const (nm "instHAppendOfAppend") [.zero])
    [LU64C, Engine.apps (.const (nm2 "List" "instAppend") [.zero]) [u64C]], a, b]
def bsizeC (b : Expr) : Expr := Engine.apps (.const (nm "bsize") []) [b]
def bgetC (b i : Expr) : Expr := Engine.apps (.const (nm "bget") []) [b, i]
def bsetC (b i v : Expr) : Expr := Engine.apps (.const (nm "bset") []) [b, i, v]
def bpushC (b v : Expr) : Expr := Engine.apps (.const (nm "bpush") []) [b, v]
def bgetNC (b i : Expr) : Expr := Engine.apps (.const (nm "bgetN") []) [b, i]
def bsetNC (b i v : Expr) : Expr := Engine.apps (.const (nm "bsetN") []) [b, i, v]
def sucC (e : Expr) : Expr := .app succC e

def bnewL : Thm := ⟨nm "bnew_L", [], L1, LU64C, .const (nm "bnew") [], nilU⟩
def bsizeL : Thm := ⟨nm "bsize_L", [LU64C], L1, u64C, bsizeC (.bvar 0), u64ofC (lenU (.bvar 0))⟩
def bgetL : Thm := ⟨nm "bget_L", [LU64C, natC], L1, u64C, bgetC (.bvar 1) (u64ofC (.bvar 0)),
  bgetNC (.bvar 1) (natModC (.bvar 0) GenBits.bigC)⟩
def bsetL : Thm := ⟨nm "bset_L", [LU64C, natC, u64C], L1, LU64C, bsetC (.bvar 2) (u64ofC (.bvar 1)) (.bvar 0),
  bsetNC (.bvar 2) (natModC (.bvar 1) GenBits.bigC) (.bvar 0)⟩
def bpushL : Thm := ⟨nm "bpush_L", [LU64C, u64C], L1, LU64C, bpushC (.bvar 1) (.bvar 0), appU (.bvar 1) (consU (.bvar 0) nilU)⟩
def lenNil64 : Thm := ⟨nm "length_nil64", [], L1, natC, lenU nilU, ofNatNatC (litC 0)⟩
def lenCons64 : Thm := ⟨nm "length_cons64", [u64C, LU64C], L1, natC, lenU (consU (.bvar 1) (.bvar 0)),
  natAddC (lenU (.bvar 0)) (ofNatNatC (litC 1))⟩
def nilApp64 : Thm := ⟨nm "nil_append64", [LU64C], L1, LU64C, appU nilU (.bvar 0), .bvar 0⟩
def consApp64 : Thm := ⟨nm "cons_append64", [u64C, LU64C, LU64C], L1, LU64C, appU (consU (.bvar 2) (.bvar 1)) (.bvar 0),
  consU (.bvar 2) (appU (.bvar 1) (.bvar 0))⟩
def bgetNNil : Thm := ⟨nm "bgetN_nil", [natC], L1, u64C, bgetNC nilU (.bvar 0), u64ofC (ofNatNatC (litC 0))⟩
def bgetNCons0 : Thm := ⟨nm "bgetN_cons0", [u64C, LU64C], L1, u64C, bgetNC (consU (.bvar 1) (.bvar 0)) zeroC, .bvar 1⟩
def bgetNConsS : Thm := ⟨nm "bgetN_consS", [u64C, LU64C, natC], L1, u64C, bgetNC (consU (.bvar 2) (.bvar 1)) (sucC (.bvar 0)),
  bgetNC (.bvar 1) (.bvar 0)⟩
def bsetNNil : Thm := ⟨nm "bsetN_nil", [natC, u64C], L1, LU64C, bsetNC nilU (.bvar 1) (.bvar 0), nilU⟩
def bsetNCons0 : Thm := ⟨nm "bsetN_cons0", [u64C, LU64C, u64C], L1, LU64C, bsetNC (consU (.bvar 2) (.bvar 1)) zeroC (.bvar 0),
  consU (.bvar 0) (.bvar 1)⟩
def bsetNConsS : Thm := ⟨nm "bsetN_consS", [u64C, LU64C, natC, u64C], L1, LU64C,
  bsetNC (consU (.bvar 3) (.bvar 2)) (sucC (.bvar 1)) (.bvar 0), consU (.bvar 3) (bsetNC (.bvar 2) (.bvar 1) (.bvar 0))⟩

def thmsBuf : List Thm := [bnewL, bsizeL, bgetL, bsetL, bpushL, lenNil64, lenCons64, nilApp64, consApp64,
  bgetNNil, bgetNCons0, bgetNConsS, bsetNNil, bsetNCons0, bsetNConsS]
def thmsU : List Thm := thmsBuf ++ thmsG

/-- the stored records are well-typed in `tabU` / `eqsU` -/
theorem thmsBuf_ok : thmsBuf.all (fun t => t.ok tabU eqsU 40) = true := by decide +kernel

abbrev CU (a b T : Expr) : Prop := Conv tabU eqsU thmsU [] a b T

theorem liftU {a b T : Expr} (c : Conv NanoLDen.tab NanoLDen.eqs thmsG [] a b T) : CU a b T :=
  TabMono.conv_mono2 tabU_ext eqsU_ext (Conv.mono (fun _ ht => List.mem_append_right _ ht) c)
theorem liftUP {a b T : Expr} (c : C a b T) : CU a b T := liftU (liftP c)
theorem memU {t : Thm} (h : t ∈ thmsBuf := by simp [thmsBuf]) : t ∈ thmsU := List.mem_append_left _ h

theorem rflU {a T : Expr} (h : HU a T) : CU a a T := .refl h
theorem cong1 {h a a' S T : Expr} (ht : HU (Engine.apps h [a]) T) (c : CU a a' S) : CU (Engine.apps h [a]) (Engine.apps h [a']) T :=
  .cong ht (.cons c .nil)
theorem cong2 {h a b a' b' S1 S2 T : Expr} (ht : HU (Engine.apps h [a, b]) T) (c1 : CU a a' S1) (c2 : CU b b' S2) :
    CU (Engine.apps h [a, b]) (Engine.apps h [a', b']) T := .cong ht (.cons c1 (.cons c2 .nil))
theorem cong3 {h a b c a' b' c' S1 S2 S3 T : Expr} (ht : HU (Engine.apps h [a, b, c]) T) (c1 : CU a a' S1)
    (c2 : CU b b' S2) (c3 : CU c c' S3) : CU (Engine.apps h [a, b, c]) (Engine.apps h [a', b', c']) T :=
  .cong ht (.cons c1 (.cons c2 (.cons c3 .nil)))

theorem hty_encBufU (ws : List UInt64) : HU (encBuf ws) LU64C := TabMono.hasTy_mono2 tabU_ext eqsU_ext (hty_encBuf ws)
theorem hty_wC (w : UInt64) : HU (wC w) u64C := tyu


theorem hty_bgetN {b i : Expr} (hb : HU b LU64C) (hi : HU i natC) : HU (bgetNC b i) u64C :=
  HasTy.head (n := nm "bgetN") (us := []) (h := ⟨[], [LU64C, natC], u64C⟩) (as := [b, i]) (by decide +kernel) rfl
    (.cons hb (.cons hi .nil))
theorem hty_bsetN {b i v : Expr} (hb : HU b LU64C) (hi : HU i natC) (hv : HU v u64C) : HU (bsetNC b i v) LU64C :=
  HasTy.head (n := nm "bsetN") (us := []) (h := ⟨[], [LU64C, natC, u64C], LU64C⟩) (as := [b, i, v]) (by decide +kernel) rfl
    (.cons hb (.cons hi (.cons hv .nil)))
theorem hty_appU {a b : Expr} (ha : HU a LU64C) (hb : HU b LU64C) : HU (appU a b) LU64C :=
  HasTy.head (n := nm2 "HAppend" "hAppend") (us := [.zero, .zero, .zero]) (h := GenBits.hHead (nm "HAppend"))
    (as := [LU64C, LU64C, LU64C, _, a, b]) (by decide +kernel) rfl
    (.cons tyu (.cons tyu (.cons (.conv tyu (by simp [eqsU, eqs, EngineAdd.opEq]; decide)) (.cons tyu (.cons ha (.cons hb .nil))))))

theorem hty_lenU {b : Expr} (hb : HU b LU64C) : HU (lenU b) natC :=
  HasTy.head (n := nm2 "List" "length") (us := [.zero]) (h := ⟨[lw], [.sort (.succ (.param lw)), lstU (.param lw)], natC⟩)
    (as := [u64C, b]) (by decide +kernel) rfl (.cons tyu (.cons hb .nil))
theorem hty_u64U {a : Expr} (ha : HU a natC) : HU (u64ofC a) u64C :=
  HasTy.head (n := nm2 "UInt64" "ofNat") (us := []) (h := ⟨[], [natC], u64C⟩) (as := [a]) (by decide +kernel) rfl (.cons ha .nil)

/-- `cons w ·` congruence -/
theorem congCons {w : UInt64} {l l' : Expr} (hl : HU l LU64C) (c : CU l l' LU64C) : CU (consU (wC w) l) (consU (wC w) l') LU64C :=
  .cong (h := .const (nm2 "List" "cons") [.zero])
    (HasTy.head (n := nm2 "List" "cons") (us := [.zero])
      (h := ⟨[AddOne.lu], [.sort (.succ AddOne.pu), .bvar 0, .app (.const (nm "List") [AddOne.pu]) (.bvar 1)], .app (.const (nm "List") [AddOne.pu]) (.bvar 2)⟩)
      (as := [u64C, wC w, l]) (by decide +kernel) rfl (.cons tyu (.cons (hty_wC w) (.cons hl .nil))))
    (.cons (rflU (T := .sort L1) tyu) (.cons (rflU (hty_wC w)) (.cons c .nil)))

/-! ## literal recursions -/

theorem conv_len64 : ∀ ws : List UInt64, CU (lenU (encBuf ws)) (litC ws.length) natC
  | [] => by
    have c1 : CU (lenU nilU) (ofNatNatC (litC 0)) natC := .inst (t := lenNil64) (as := []) memU .nil
    simpa [encBuf] using Conv.trans c1 (liftUP (GenRd.conv_ofNat 0))
  | w :: ws => by
    have c1 : CU (lenU (encBuf (w :: ws))) (natAddC (lenU (encBuf ws)) (ofNatNatC (litC 1))) natC :=
      .inst (t := lenCons64) (as := [wC w, encBuf ws]) memU (.cons (hty_wC w) (.cons (hty_encBufU ws) .nil))
    have hl : HU (lenU (encBuf ws)) natC := HasTy.head (n := nm2 "List" "length") (us := [.zero])
      (h := ⟨[lw], [.sort (.succ (.param lw)), lstU (.param lw)], natC⟩) (as := [u64C, encBuf ws]) (by decide +kernel) rfl
      (.cons tyu (.cons (hty_encBufU ws) .nil))
    have c2 : CU (natAddC (lenU (encBuf ws)) (ofNatNatC (litC 1))) (natAddC (litC ws.length) (litC 1)) natC :=
      .cong (h := .const AddOne.hAddN [.zero, .zero, .zero])
        (HasTy.head (n := AddOne.hAddN) (us := [.zero, .zero, .zero]) (h := ⟨[AddOne.lu, AddOne.lv, AddOne.lw], AddOne.hAddTs, .bvar 3⟩)
          (as := [natC, natC, natC, instAddE, _, _]) (by decide +kernel) rfl
          (.cons tyu (.cons tyu (.cons (.conv tyu (by simp [eqsU, eqs, EngineAdd.opEq]; decide))
            (.cons tyu (.cons hl (.cons tyu .nil)))))))
        (.cons (rflU (T := .sort L1) tyu) (.cons (rflU (T := .sort L1) tyu) (.cons (rflU (T := .sort L1) tyu)
          (.cons (rflU (T := apps (.const (nm "HAdd") [.zero, .zero, .zero]) [natC, natC, natC]) tyu)
          (.cons (conv_len64 ws) (.cons (liftUP (GenRd.conv_ofNat 1)) .nil))))))
    simpa using Conv.trans c1 (Conv.trans c2 (liftUP (conv_add ws.length 1)))

theorem conv_bgetN : ∀ (ws : List UInt64) (n : Nat), CU (bgetNC (encBuf ws) (litC n)) (wC (ws.getD n 0)) u64C
  | [], n => by
    have c1 : CU (bgetNC nilU (litC n)) (u64ofC (ofNatNatC (litC 0))) u64C :=
      .inst (t := bgetNNil) (as := [litC n]) memU (.cons .lit .nil)
    have c2 : CU (u64ofC (ofNatNatC (litC 0))) (u64ofC (litC 0)) u64C := cong1 (h := .const (nm2 "UInt64" "ofNat") []) tyu (liftUP (GenRd.conv_ofNat 0))
    simpa [encBuf, wC] using Conv.trans c1 c2
  | w :: ws, 0 => by
    have c1 : CU (bgetNC (encBuf (w :: ws)) (litC 0)) (bgetNC (consU (wC w) (encBuf ws)) zeroC) u64C :=
      cong2 (hty_bgetN (hty_encBufU (w :: ws)) .lit) (rflU (hty_encBufU (w :: ws))) .lit0
    have c2 : CU (bgetNC (consU (wC w) (encBuf ws)) zeroC) (wC w) u64C :=
      .inst (t := bgetNCons0) (as := [wC w, encBuf ws]) memU (.cons (hty_wC w) (.cons (hty_encBufU ws) .nil))
    simpa using Conv.trans c1 c2
  | w :: ws, n + 1 => by
    have c1 : CU (bgetNC (encBuf (w :: ws)) (litC (n + 1))) (bgetNC (consU (wC w) (encBuf ws)) (sucC (litC n))) u64C :=
      cong2 (hty_bgetN (hty_encBufU (w :: ws)) .lit) (rflU (hty_encBufU (w :: ws))) .litS
    have c2 : CU (bgetNC (consU (wC w) (encBuf ws)) (sucC (litC n))) (bgetNC (encBuf ws) (litC n)) u64C :=
      .inst (t := bgetNConsS) (as := [wC w, encBuf ws, litC n]) memU (.cons (hty_wC w) (.cons (hty_encBufU ws) (.cons .lit .nil)))
    simpa using Conv.trans c1 (Conv.trans c2 (conv_bgetN ws n))

theorem conv_bsetN : ∀ (ws : List UInt64) (n : Nat) (v : UInt64),
    CU (bsetNC (encBuf ws) (litC n) (wC v)) (encBuf (ws.set n v)) LU64C
  | [], n, v => by
    have c1 : CU (bsetNC nilU (litC n) (wC v)) nilU LU64C :=
      .inst (t := bsetNNil) (as := [litC n, wC v]) memU (.cons .lit (.cons (hty_wC v) .nil))
    simpa [encBuf] using c1
  | w :: ws, 0, v => by
    have c1 : CU (bsetNC (encBuf (w :: ws)) (litC 0) (wC v)) (bsetNC (consU (wC w) (encBuf ws)) zeroC (wC v)) LU64C :=
      cong3 (hty_bsetN (hty_encBufU (w :: ws)) .lit (hty_wC v)) (rflU (hty_encBufU (w :: ws))) .lit0 (rflU (hty_wC v))
    have c2 : CU (bsetNC (consU (wC w) (encBuf ws)) zeroC (wC v)) (consU (wC v) (encBuf ws)) LU64C :=
      .inst (t := bsetNCons0) (as := [wC w, encBuf ws, wC v]) memU (.cons (hty_wC w) (.cons (hty_encBufU ws) (.cons (hty_wC v) .nil)))
    simpa [encBuf] using Conv.trans c1 c2
  | w :: ws, n + 1, v => by
    have c1 : CU (bsetNC (encBuf (w :: ws)) (litC (n + 1)) (wC v)) (bsetNC (consU (wC w) (encBuf ws)) (sucC (litC n)) (wC v)) LU64C :=
      cong3 (hty_bsetN (hty_encBufU (w :: ws)) .lit (hty_wC v)) (rflU (hty_encBufU (w :: ws))) .litS (rflU (hty_wC v))
    have c2 : CU (bsetNC (consU (wC w) (encBuf ws)) (sucC (litC n)) (wC v)) (consU (wC w) (bsetNC (encBuf ws) (litC n) (wC v))) LU64C :=
      .inst (t := bsetNConsS) (as := [wC w, encBuf ws, litC n, wC v]) memU
        (.cons (hty_wC w) (.cons (hty_encBufU ws) (.cons .lit (.cons (hty_wC v) .nil))))
    have c3 := congCons (w := w) (hty_bsetN (hty_encBufU ws) .lit (hty_wC v)) (conv_bsetN ws n v)
    simpa [encBuf] using Conv.trans c1 (Conv.trans c2 c3)

theorem conv_app : ∀ ws r : List UInt64, CU (appU (encBuf ws) (encBuf r)) (encBuf (ws ++ r)) LU64C
  | [], r => by
    rw [List.nil_append]
    exact (.inst (t := nilApp64) (as := [encBuf r]) memU (.cons (hty_encBufU r) .nil) : CU (appU nilU (encBuf r)) (encBuf r) LU64C)
  | w :: ws, r => by
    have c1 : CU (appU (encBuf (w :: ws)) (encBuf r)) (consU (wC w) (appU (encBuf ws) (encBuf r))) LU64C :=
      .inst (t := consApp64) (as := [wC w, encBuf ws, encBuf r]) memU
        (.cons (hty_wC w) (.cons (hty_encBufU ws) (.cons (hty_encBufU r) .nil)))
    have c2 := congCons (w := w) (hty_appU (hty_encBufU ws) (hty_encBufU r)) (conv_app ws r)
    simpa [encBuf] using Conv.trans c1 c2

/-! ## the five operations on encoded arguments -/

theorem conv_bnew : CU (.const (nm "bnew") []) (encBuf []) LU64C := .inst (t := bnewL) (as := []) memU .nil

theorem conv_bsize (ws : List UInt64) : CU (bsizeC (encBuf ws)) (u64ofC (litC (ws.length % big))) u64C := by
  have c1 : CU (bsizeC (encBuf ws)) (u64ofC (lenU (encBuf ws))) u64C :=
    .inst (t := bsizeL) (as := [encBuf ws]) memU (.cons (hty_encBufU ws) .nil)
  have c2 : CU (u64ofC (lenU (encBuf ws))) (u64ofC (litC ws.length)) u64C :=
    cong1 (h := .const (nm2 "UInt64" "ofNat") []) (hty_u64U (hty_lenU (hty_encBufU ws))) (conv_len64 ws)
  exact .trans c1 (.trans c2 (liftU (conv_wrap _)))

theorem conv_bget (ws : List UInt64) (i : Nat) (hi : i < big) :
    CU (bgetC (encBuf ws) (u64ofC (litC i))) (wC (ws.getD i 0)) u64C := by
  have c1 : CU (bgetC (encBuf ws) (u64ofC (litC i))) (bgetNC (encBuf ws) (natModC (litC i) GenBits.bigC)) u64C :=
    .inst (t := bgetL) (as := [encBuf ws, litC i]) memU (.cons (hty_encBufU ws) (.cons .lit .nil))
  have c2 : CU (bgetNC (encBuf ws) (natModC (litC i) GenBits.bigC)) (bgetNC (encBuf ws) (litC (i % big))) u64C :=
    cong2 (hty_bgetN (hty_encBufU ws) tyu) (rflU (hty_encBufU ws)) (liftUP (conv_modM big (by decide) i))
  rw [Nat.mod_eq_of_lt hi] at c2
  exact .trans c1 (.trans c2 (conv_bgetN ws i))

theorem conv_bset (ws : List UInt64) (i : Nat) (hi : i < big) (v : UInt64) :
    CU (bsetC (encBuf ws) (u64ofC (litC i)) (wC v)) (encBuf (ws.set i v)) LU64C := by
  have c1 : CU (bsetC (encBuf ws) (u64ofC (litC i)) (wC v)) (bsetNC (encBuf ws) (natModC (litC i) GenBits.bigC) (wC v)) LU64C :=
    .inst (t := bsetL) (as := [encBuf ws, litC i, wC v]) memU (.cons (hty_encBufU ws) (.cons .lit (.cons (hty_wC v) .nil)))
  have c2 : CU (bsetNC (encBuf ws) (natModC (litC i) GenBits.bigC) (wC v)) (bsetNC (encBuf ws) (litC (i % big)) (wC v)) LU64C :=
    cong3 (hty_bsetN (hty_encBufU ws) tyu (hty_wC v)) (rflU (hty_encBufU ws)) (liftUP (conv_modM big (by decide) i)) (rflU (hty_wC v))
  rw [Nat.mod_eq_of_lt hi] at c2
  exact .trans c1 (.trans c2 (conv_bsetN ws i v))

theorem conv_bpush (ws : List UInt64) (v : UInt64) : CU (bpushC (encBuf ws) (wC v)) (encBuf (ws ++ [v])) LU64C := by
  have c1 : CU (bpushC (encBuf ws) (wC v)) (appU (encBuf ws) (encBuf [v])) LU64C :=
    .inst (t := bpushL) (as := [encBuf ws, wC v]) memU (.cons (hty_encBufU ws) (.cons (hty_wC v) .nil))
  exact .trans c1 (conv_app ws [v])

theorem trName_bnew : trName "bnew" = nm "bnew" := by decide +kernel
theorem trName_bsize : trName "bsize" = nm "bsize" := by decide +kernel
theorem trName_bget : trName "bget" = nm "bget" := by decide +kernel
theorem trName_bset : trName "bset" = nm "bset" := by decide +kernel
theorem trName_bpush : trName "bpush" = nm "bpush" := by decide +kernel

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabU : ∀ n hd, tabU n = some hd → tab n = some hd) (heqsU : ∀ p ∈ eqsU, p ∈ eqs) (hG : ∀ t ∈ thmsU, t ∈ thms)
include acc hP hnat htab heqs hthms hps htabU heqsU hG

/-- **the primitive `bnew`** -/
theorem case_bnew {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encBuf o kf thms vs) as vs') (hp : ExprSpec.prim "bnew" vs' = some r) :
    GenR.R M φ encBuf o kf thms vs (ExprSpec.apps (.c "bnew" []) as) r := by
  obtain ⟨rfl, rfl⟩ : vs' = [] ∧ r = .b [] := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "bnew" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "bnew" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq' t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "bnew") (by decide) as (.c "bnew" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq', ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "bnew" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabU heqsU (Conv.mono hG conv_bnew))
      refine ⟨X, ?_, ?_⟩
      · cases hpw
        rw [N_call (by decide), substB_apps, List.map_map, trName_bnew]
        simpa [Engine.apps, spArgs] using d1
      · simpa [encV, wC, big] using d2

/-- **the primitive `bsize`** -/
theorem case_bsize {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encBuf o kf thms vs) as vs') (hp : ExprSpec.prim "bsize" vs' = some r) :
    GenR.R M φ encBuf o kf thms vs (ExprSpec.apps (.c "bsize" []) as) r := by
  obtain ⟨ws, rfl, rfl⟩ : ∃ ws, vs' = [.b ws] ∧ r = .w ws.length.toUInt64 := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨_, rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "bsize" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "bsize" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq' t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "bsize") (by decide) as (.c "bsize" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq', ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "bsize" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabU heqsU (Conv.mono hG (conv_bsize ws)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_bsize]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · simpa [encV, wC, big] using d2

/-- **the primitive `bget`** -/
theorem case_bget {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encBuf o kf thms vs) as vs') (hp : ExprSpec.prim "bget" vs' = some r) :
    GenR.R M φ encBuf o kf thms vs (ExprSpec.apps (.c "bget" []) as) r := by
  obtain ⟨ws, i, rfl, rfl⟩ : ∃ ws i, vs' = [.b ws, .w i] ∧ r = .w (ws.getD i.toNat 0) := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨_, _, rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "bget" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "bget" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq' t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "bget") (by decide) as (.c "bget" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq', ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "bget" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabU heqsU (Conv.mono hG (conv_bget ws i.toNat (by simpa [big] using i.toNat_lt))))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_bget]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · simpa [encV, wC, big] using d2

/-- **the primitive `bset`** -/
theorem case_bset {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encBuf o kf thms vs) as vs') (hp : ExprSpec.prim "bset" vs' = some r) :
    GenR.R M φ encBuf o kf thms vs (ExprSpec.apps (.c "bset" []) as) r := by
  obtain ⟨ws, i, v, rfl, rfl⟩ : ∃ ws i v, vs' = [.b ws, .w i, .w v] ∧ r = .b (ws.set i.toNat v) := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨_, _, _, rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "bset" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "bset" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq' t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "bset") (by decide) as (.c "bset" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq', ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "bset" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabU heqsU (Conv.mono hG (conv_bset ws i.toNat (by simpa [big] using i.toNat_lt) v)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_bset]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · simpa [encV, wC, big] using d2

/-- **the primitive `bpush`** -/
theorem case_bpush {vs : List ExprSpec.V} {as : List X} {vs' : List ExprSpec.V} {r : ExprSpec.V}
    (hpw : Pw (GenR.R M φ encBuf o kf thms vs) as vs') (hp : ExprSpec.prim "bpush" vs' = some r) :
    GenR.R M φ encBuf o kf thms vs (ExprSpec.apps (.c "bpush" []) as) r := by
  obtain ⟨ws, v, rfl, rfl⟩ : ∃ ws v, vs' = [.b ws, .w v] ∧ r = .b (ws ++ [v]) := by
    unfold ExprSpec.prim at hp
    split at hp
    all_goals first
      | (simp_all; done)
      | (cases hp; exact ⟨_, _, rfl, rfl⟩)
  refine R_call_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    obtain ⟨ps, hm, hsig | ⟨-, hpr⟩⟩ := xshApp_call (by decide) hx
    · exact absurd (hps.noPrim "bpush" (by simp [hsig])) (by simp [VType.primSig])
    · rw [noNC_apps] at hnc
      simp only [noNC, outside, Bool.and_eq_true] at hnc
      have hauxa : ∀ q ∈ spArgs ii (.c "bpush" []) as, ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
        intro q hq' t ht
        apply haux t
        rw [auxEqs_spine_eq (n := "bpush") (by decide) as (.c "bpush" []) rfl]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq', ht⟩)
      obtain ⟨xs, dterm, denc⟩ := pw_den rfl hfl ρ dd (spArgs_fst ii as (.c "bpush" [])) hpw hnc.2 hm hauxa
      have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
      obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
        (TabMono.conv_mono2 htabU heqsU (Conv.mono hG (conv_bpush ws v)))
      refine ⟨X, ?_, ?_⟩
      · rw [N_call (by decide), substB_apps, List.map_map, trName_bpush]
        obtain ⟨F, ys, dF, dys, rfl⟩ := apps_inv d1
        obtain rfl := DenL.functional' dys denc
        exact den_apps dF dterm
      · simpa [encV, wC, big] using d2
end sem

end Bridge.GenBuf
