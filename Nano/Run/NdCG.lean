/- Machine bridge (Opus box E), part (B): Gen's reference code relation (GenRef's CG / CT / CGs) emits exactly the
J templates of NdSem.lean: `Mt c l h E X` = the words c are `l.map encG`, except at the exit placeholders E
(absolute word indices, inside [h, h + |l|)), where c has 0 and l has `jal x0` to the exit target X. -/
import Nano.Run.NdRun
import Nano.Codegen.GenRef
import Nano.Run.MachExact
import Nano.Run.ExprBridge
namespace Templates
open CallProbe C GenRef ParSpec

def Mt (c : List UInt64) (l : List J) (h : Nat) (E : List Nat) (X : Nat) : Prop :=
  c.length = l.length ∧ (∀ e ∈ E, h ≤ e ∧ e < h + l.length) ∧
  ∀ j, j < l.length → (h + j ∈ E → c[j]? = some 0 ∧ l[j]? = some (.jal 0 ((X : Int) - ((h + j : Nat) : Int)))) ∧
    (h + j ∉ E → c[j]? = l[j]?.map encG)

theorem Mt.plain (l : List J) (h X : Nat) : Mt (l.map encG) l h [] X :=
  ⟨by simp, by simp, fun j hj => ⟨by simp, fun _ => by simp⟩⟩

theorem Mt.app {c1 c2 : List UInt64} {l1 l2 : List J} {h : Nat} {E1 E2 : List Nat} {X : Nat}
    (h1 : Mt c1 l1 h E1 X) (h2 : Mt c2 l2 (h + l1.length) E2 X) : Mt (c1 ++ c2) (l1 ++ l2) h (E1 ++ E2) X := by
  obtain ⟨a1, b1, f1⟩ := h1; obtain ⟨a2, b2, f2⟩ := h2
  refine ⟨by simp [a1, a2], ?_, ?_⟩
  · intro e he; simp only [List.mem_append] at he
    rcases he with he | he
    · have := b1 e he; simp; omega
    · have := b2 e he; simp; omega
  · intro j hj
    by_cases hj1 : j < l1.length
    · have q := f1 j hj1
      have n2 : h + j ∉ E2 := fun m => by have := b2 _ m; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left hj1]
      refine ⟨fun m => q.1 (by simp only [List.mem_append] at m; exact m.resolve_right n2),
        fun m => q.2 (fun m' => m (List.mem_append_left _ m'))⟩
    · have q := f2 (j - l1.length) (by simp at hj; omega)
      have n1 : h + j ∉ E1 := fun m => by have := b1 _ m; omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), a1]
      rw [show h + l1.length + (j - l1.length) = h + j by omega] at q
      refine ⟨fun m => q.1 (by simp only [List.mem_append] at m; exact m.resolve_left n1),
        fun m => q.2 (fun m' => m (List.mem_append_right _ m'))⟩

/-- an emitter with the template property, emitted at word h -/
theorem em_of {F : Buf → Buf} {t : Nat → List J} {B h : Nat}
    (hF : ∀ o : Buf, o.length < B → F o = o ++ (t o.length).map encG) (hh : h < B) : em F h = (t h).map encG := by
  unfold em; rw [hF _ (by simpa using hh)]; simp

/-- Gen's jump word `g13 rd a b` (a, b < 2^32) is `jal rd (b − a)` -/
theorem g13_enc (rd : Nat) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    g13 rd.toUInt64 a.toUInt64 b.toUInt64 = encG (.jal rd ((b : Int) - (a : Int))) := by
  unfold g13; simp only [encG]; congr 1
  rw [Fixup.off_eq, iu_ofInt]
  congr 1
  simp [Nat.toUInt64]; omega

theorem jw_enc (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    jw 0 a b = encG (.jal 0 ((b : Int) - (a : Int))) := g13_enc 0 a b ha hb

/-- **the IF head of every row of the comparison table** is `cmpJ c`, the row's branch `+2` -/
theorem ifHdM_enc (c : Nat) : ifHdM c = [cmpJ c].map encG := by
  have i8 : iu 8 = 8 := by decide
  unfold ifHdM cmpJ cmpR
  cases (CmpTab.row c).br <;> cases (CmpTab.row c).swap <;> simp [encG, brJ, CmpTab.Br.f3, i8]

theorem ifHd_enc (c : Nat) (hc : c < 2 ^ 32) : ifHd c.toUInt64 = [cmpJ c].map encG := by
  rw [ifHd, U64.toU_toNat _ (by omega), ifHdM_enc]

/-- A2': the signed IF's head is `cmpJ 3` = `blt t0, t1, +2` -/
theorem ifHdS_enc : ifHdS = [cmpJ 3].map encG := ifHdM_enc 3

theorem lp_enc (p : Nat) (hp : p < 251) :
    lpHd p.toUInt64 = [encG (.ld 5 8 (slotOff p 0)), encG (.beq 5 0 2)] ∧
    lpDec p.toUInt64 = [encG (.addi 5 5 (-1)), encG (.sd 5 8 (slotOff p 0))] := by
  have g := g24_off p 0 hp (by decide)
  have e0 : (0 : Nat).toUInt64 = 0 := rfl
  rw [e0] at g
  have ho : offOf p 0 = slotOff p 0 := by unfold offOf slotOff; split <;> rfl
  have i4 : iu (4 * 2) = 8 := by decide
  have im : iu (-1) = g_901 := by decide
  refine ⟨?_, ?_⟩ <;> simp [lpHd, lpDec, encG, g, ho, im] <;> rfl

/-! ## inversion of the reference relation, one lemma per node tag -/
section inv
variable {K : GenRef.Cx}

theorem inv_const {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 1) :
    c = em (fun o => g21 (g23 o 5 (tg K.X (i + 1)))) h ∧ i' = i + 2 ∧ E = [] := by
  cases hc <;> first | exact ⟨rfl, rfl, rfl⟩ | simp_all

theorem inv_local {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 2) :
    SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) ∧
    c = em (g25 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2))) h ∧ i' = i + 3 ∧ E = [] := by
  cases hc <;> first | exact ⟨by assumption, rfl, rfl, rfl⟩ | simp_all

theorem inv_bin {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 3) :
    ∃ ca cb i1 Ea Eb, tg K.X (i + 1) - 1 < 10 ∧ CG K (d + 2) (i + 2) h ca i1 Ea ∧
      CR K (d + 1) i1 (h + ca.length) 8 cb i' Eb ∧
      c = ca ++ cb ++ em (fun o => g31 o (tg K.X (i + 1))) (h + ca.length + cb.length) ∧ E = Ea ++ Eb := by
  cases hc <;> first | exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, rfl, rfl⟩ | simp_all

theorem inv_ite {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 4) (hn : ¬ SPat K.X i) :
    ∃ ca cb ct ce i1 i2 i3 Ea Eb Et Ee, tg K.X (i + 1) - 1 < 4 ∧
      CG K (d + 6) (i + 2) h ca i1 Ea ∧ CR K (d + 5) i1 (h + ca.length) 16 cb i2 Eb ∧
      CG K (d + 3) i2 (h + ca.length + cb.length + 2) ct i3 Et ∧
      CG K (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i' Ee ∧
      c = ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce ∧
      E = Ea ++ Eb ++ Et ++ Ee := by
  cases hc <;> first
    | exact ⟨_, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption,
        rfl, rfl⟩
    | (exfalso; apply hn; assumption)
    | simp_all

/-- A2': the signed IF's code (value mode) -/
theorem inv_site {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 4) (hs : SPat K.X i) :
    ∃ ca cb ct ce i3 Et Ee, SlotOk K (tg K.X (i + 5)) 1 ∧ SlotOk K (tg K.X (i + 12)) 1 ∧
      ca = em (g25 256 K.p (tg K.X (i + 5)) 1) h ∧ cb = em (sB K.p (tg K.X (i + 12))) (h + ca.length) ∧
      CG K (d + 3) (i + 16) (h + ca.length + cb.length + 2) ct i3 Et ∧
      CG K (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i' Ee ∧
      c = ca ++ cb ++ ifHdS ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce ∧
      E = Et ++ Ee := by
  cases hc <;> first
    | exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
        rfl, rfl⟩
    | (exfalso; rename_i hn _ _ _ _ _ _; exact hn hs)
    | simp_all

/-- A2': the signed IF's code (tail mode) -/
theorem invT_site {hd d i h c i' E} (hc : CT K hd d i h c i' E) (t : tg K.X i = 4) (hs : SPat K.X i) :
    ∃ ca cb ct ce i3 Et Ee, SlotOk K (tg K.X (i + 5)) 1 ∧ SlotOk K (tg K.X (i + 12)) 1 ∧
      ca = em (g25 256 K.p (tg K.X (i + 5)) 1) h ∧ cb = em (sB K.p (tg K.X (i + 12))) (h + ca.length) ∧
      CT K hd (d + 3) (i + 16) (h + ca.length + cb.length + 2) ct i3 Et ∧
      CT K hd (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i' Ee ∧
      c = ca ++ cb ++ ifHdS ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce ∧
      E = Et ++ Ee := by
  cases hc <;> first
    | exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
        rfl, rfl⟩
    | (exfalso; rename_i hn _ _ _ _ _ _; exact hn hs)
    | simp_all

theorem inv_lett {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 5) (hn : ¬ FPat K.X i) :
    ∃ cv cb i1 Ev Eb, SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) ∧ CG K (d + 2) (i + 3) h cv i1 Ev ∧
      CG K d i1 (h + cv.length + (em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length)).length) cb i' Eb ∧
      c = cv ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length) ++ cb ∧ E = Ev ++ Eb := by
  cases hc <;> first | exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, rfl, rfl⟩ | (exact absurd (by assumption) hn) | simp_all

theorem inv_free {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 5) (hp : FPat K.X i) :
    ∃ cb, SlotOk K (tg K.X (i + 1)) 1 ∧ SlotOk K (tg K.X (i + 6)) 1 ∧ CG K d (i + 8) (h + 3) cb i' E ∧
      c = frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) h ++ cb := by
  cases hc with
  | free _ _ a b c => exact ⟨_, a, b, c, rfl⟩
  | lett _ q => exact absurd hp q
  | _ => simp_all

theorem inv_pair {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 6) :
    tg K.X (i + 1) < 251 ∧ CGo K d (i + 2) h (tg K.X (i + 1)).toNat c i' E := by
  cases hc <;> first | exact ⟨by assumption, by assumption⟩ | simp_all

theorem inv_call {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 8) :
    ∃ ca, tg K.X (i + 2) < 251 ∧ tg K.X (i + 1) < bsize K.T ∧ CGo K (d + 1) (i + 3) h (tg K.X (i + 2)).toNat ca i' E ∧
      c = ca ++ [g13 1 (h + ca.length).toUInt64 (bget K.T (tg K.X (i + 1)))] := by
  cases hc <;> first | exact ⟨_, by assumption, by assumption, by assumption, rfl⟩ | simp_all

theorem inv_prim {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 9) :
    ∃ ca, g86 (tg K.X (i + 1)) = 1 ∧
      CGo K (d + 1) (i + 2) h (g33 (tg K.X (i + 1))).toNat ca i' E ∧
      c = ca ++
        em (fun o => g32 o (tg K.X (i + 1)) K.u) (h + ca.length) := by
  cases hc with
  | prim _ a b => exact ⟨_, a, b, rfl⟩
  | _ => simp_all

theorem inv_loop {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 10) :
    ∃ cz cs i1 Ez Es, d = 1 ∧ CT K h 3 (i + 1) (h + 3) cz i1 Ez ∧ CT K h 1 i1 (h + 3 + cz.length + 2) cs i' Es ∧
      c = lpHd K.p ++ [jw 0 (h + 2) (h + 3 + cz.length)] ++ cz ++ lpDec K.p ++ cs ∧ E = Ez ++ Es := by
  cases hc with
  | loop _ a b => exact ⟨_, _, _, _, _, rfl, a, b, rfl, rfl⟩
  | _ => simp_all

theorem inv_cont11 {d i h c i' E} (hc : CG K d i h c i' E) (t : tg K.X i = 11) : False := by
  cases hc <;> simp_all

theorem invT_val {hd d i h c i' E} (hc : CT K hd d i h c i' E) (t4 : tg K.X i ≠ 4) (t5 : tg K.X i ≠ 5)
    (t11 : tg K.X i ≠ 11) :
    ∃ cv Ev, CG K (d + 1) i h cv i' Ev ∧ c = cv ++ [0] ∧ E = Ev ++ [h + cv.length] := by
  cases hc <;> first | exact ⟨_, _, by assumption, rfl, rfl⟩ | simp_all

theorem invT_cont {hd d i h c i' E} (hc : CT K hd d i h c i' E) (t : tg K.X i = 11) :
    ∃ cv, CG K (d + 1) (i + 1) h cv i' [] ∧ E = [] ∧
      c = cv ++ em (g26 256 K.p 1 (K.p - 1) 8) (h + cv.length) ++
        [jw 0 (h + cv.length + (em (g26 256 K.p 1 (K.p - 1) 8) (h + cv.length)).length) hd] := by
  cases hc <;> first | exact ⟨_, by assumption, rfl, rfl⟩ | simp_all

theorem invT_ite {hd d i h c i' E} (hc : CT K hd d i h c i' E) (t : tg K.X i = 4) (hn : ¬ SPat K.X i) :
    ∃ ca cb ct ce i1 i2 i3 Ea Eb Et Ee, tg K.X (i + 1) - 1 < 4 ∧
      CG K (d + 6) (i + 2) h ca i1 Ea ∧ CR K (d + 5) i1 (h + ca.length) 16 cb i2 Eb ∧
      CT K hd (d + 3) i2 (h + ca.length + cb.length + 2) ct i3 Et ∧
      CT K hd (d + 1) i3 (h + ca.length + cb.length + 2 + ct.length + 1) ce i' Ee ∧
      c = ca ++ cb ++ ifHd (tg K.X (i + 1)) ++
        [jw 0 (h + ca.length + cb.length + 1) (h + ca.length + cb.length + 2 + ct.length + 1)] ++ ct ++
        [jw 0 (h + ca.length + cb.length + 2 + ct.length) (h + ca.length + cb.length + 2 + ct.length + 1 + ce.length)] ++ ce ∧
      E = Ea ++ Eb ++ Et ++ Ee := by
  cases hc <;> first
    | exact ⟨_, _, _, _, _, _, _, _, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption,
        rfl, rfl⟩
    | (exfalso; apply hn; assumption)
    | simp_all

theorem invT_lett {hd d i h c i' E} (hc : CT K hd d i h c i' E) (t : tg K.X i = 5) (hn : ¬ FPat K.X i) :
    ∃ cv cb i1 Ev Eb, SlotOk K (tg K.X (i + 1)) (tg K.X (i + 2)) ∧ CG K (d + 2) (i + 3) h cv i1 Ev ∧
      CT K hd d i1 (h + cv.length + (em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length)).length) cb i' Eb ∧
      c = cv ++ em (g26 256 K.p (tg K.X (i + 1)) (tg K.X (i + 2)) 8) (h + cv.length) ++ cb ∧ E = Ev ++ Eb := by
  cases hc <;> first | exact ⟨_, _, _, _, _, by assumption, by assumption, by assumption, rfl, rfl⟩ | (exact absurd (by assumption) hn) | simp_all

theorem invT_free {hd d i h c i' E} (hc : CT K hd d i h c i' E) (t : tg K.X i = 5) (hp : FPat K.X i) :
    ∃ cb, SlotOk K (tg K.X (i + 1)) 1 ∧ SlotOk K (tg K.X (i + 6)) 1 ∧ CT K hd d (i + 8) (h + 3) cb i' E ∧
      c = frC K.p (tg K.X (i + 6)) (tg K.X (i + 1)) h ++ cb := by
  cases hc with
  | free _ _ a b c => exact ⟨_, a, b, c, rfl⟩
  | lett _ q => exact absurd hp q
  | _ => simp_all

theorem inv_o {d i h n c i' E} (hc : CGo K d i h n c i' E) : ∃ c2,
    CGs K d (lead K n PushW.cap i).2.1 (h + (ldC K i n h).length) (lead K n PushW.cap i).2.2 c2 i' E ∧ c = ldC K i n h ++ c2 := by
  cases hc; exact ⟨_, by assumption, rfl⟩

theorem invS_nil {d i h c i' E} (hc : CGs K d i h 0 c i' E) : c = [] ∧ i' = i ∧ E = [] := by
  cases hc; exact ⟨rfl, rfl, rfl⟩

theorem invS_cons {d i h n c i' E} (hc : CGs K d i h (n + 1) c i' E) :
    ∃ c1 cs i1 E1 Es, CG K (d + n) i h c1 i1 E1 ∧ CGs K d i1 (h + c1.length) n cs i' Es ∧ c = c1 ++ cs ∧
      E = E1 ++ Es := by
  cases hc; exact ⟨_, _, _, _, _, by assumption, by assumption, rfl, rfl⟩

end inv

/-! ## bounds on an AST node, serialization at a cursor, the context link -/

mutual
/-- field bounds (all < 2^32), prim operand counts as Gen reads them, CONTINUE only with p ≥ 1 -/
def NB (p : Nat) : Nd → Prop
  | .const _ => True
  | .loc s w => s < 2 ^ 32 ∧ w < 2 ^ 32
  | .bin op a b => op < 2 ^ 32 ∧ NB p a ∧ NB p b
  | .ite c a b t e => c < 2 ^ 32 ∧ NB p a ∧ NB p b ∧ NB p t ∧ NB p e
  | .letE s w v b => s < 2 ^ 32 ∧ w < 2 ^ 32 ∧ NB p v ∧ NB p b
  | .pair cs => cs.length < 2 ^ 32 ∧ NBL p cs
  | .call id as => id < 2 ^ 32 ∧ as.length < 2 ^ 32 ∧ NBL p as
  | .prim pn as => pn < 2 ^ 32 ∧ as.length = (g33 pn.toUInt64).toNat ∧ NBL p as
  | .loop z s => NB p z ∧ NB p s
  | .cont e => 1 ≤ p ∧ NB p e
def NBL (p : Nat) : List Nd → Prop
  | [] => True
  | c :: cs => NB p c ∧ NBL p cs
end

mutual
/-- every BIN op is a row of the operator table (`OpTab.OpOk`); `free` occurs only as the statement of `frV` -/
def OpV : Nd → Prop
  | .bin op a b => OpTab.OpOk op ∧ OpV a ∧ OpV b
  | .ite _ a b t e => OpV a ∧ OpV b ∧ OpV t ∧ OpV e
  | .letE _ w v b => (frV w v = none → OpV v) ∧ OpV b
  | .pair cs => OpL cs
  | .call _ as => OpL as
  | .prim pn as => (pn ≠ 10 ∧ pn ≤ 13) ∧ OpL as
  | .loop z s => OpV z ∧ OpV s
  | .cont e => OpV e
  | _ => True
def OpL : List Nd → Prop
  | [] => True
  | c :: cs => OpV c ∧ OpL cs
end

def SerAt (X : Buf) (i : Nat) (l : List UInt64) : Prop := ∀ j, j < l.length → tg X (i + j) = l.getD j 0

theorem SerAt.app {X : Buf} {i : Nat} {l1 l2 : List UInt64} (h : SerAt X i (l1 ++ l2)) :
    SerAt X i l1 ∧ SerAt X (i + l1.length) l2 := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [h j (by simp; omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · rw [show i + l1.length + j = i + (l1.length + j) by omega, h _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem SerAt.cons {X : Buf} {i : Nat} {a : UInt64} {l : List UInt64} (h : SerAt X i (a :: l)) :
    tg X i = a ∧ SerAt X (i + 1) l := by
  refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
  rw [show i + 1 + j = i + (j + 1) by omega, h _ (by simp; omega)]; simp

theorem toU32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : a.toUInt64 = b.toUInt64) : a = b := by
  have := congrArg UInt64.toNat h; simp [Nat.toUInt64, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at this; exact this

/-- A2': a signed IF node's words are Gen's pattern, with its two slots at i + 5, i + 12 and the then arm at i + 16 -/
theorem sig_spat {X : Buf} {i c : Nat} {a b t e : Nd} {s s' : Nat} (sa : SerAt X i (Nd.ite c a b t e).ser)
    (h : sigS c a b = some (s, s')) :
    SPat X i ∧ tg X (i + 5) = s.toUInt64 ∧ tg X (i + 12) = s'.toUInt64 ∧ SerAt X (i + 16) (t.ser ++ e.ser) := by
  unfold sigS at h
  split at h
  · rename_i s0 u s0' u'
    split at h
    · rename_i hu
      obtain ⟨hu1, hu2⟩ := hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      subst hu1 hu2
      have q : ∀ j, j < 16 → tg X (i + j) = (Nd.ite 2 (.bin 1 (.loc s0 1) (.const 9223372036854775808))
          (.bin 1 (.loc s0' 1) (.const 9223372036854775808)) t e).ser.getD j 0 :=
        fun j hj => sa j (by simp [Nd.ser]; omega)
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simpa [Nd.ser] using q 1 (by decide)
      · simpa [Nd.ser] using q 2 (by decide)
      · simpa [Nd.ser] using q 3 (by decide)
      · simpa [Nd.ser] using q 4 (by decide)
      · simpa [Nd.ser] using q 6 (by decide)
      · simpa [Nd.ser] using q 7 (by decide)
      · simpa [Nd.ser, g_997] using q 8 (by decide)
      · simpa [Nd.ser] using q 9 (by decide)
      · simpa [Nd.ser] using q 10 (by decide)
      · simpa [Nd.ser] using q 11 (by decide)
      · simpa [Nd.ser] using q 13 (by decide)
      · simpa [Nd.ser] using q 14 (by decide)
      · simpa [Nd.ser, g_997] using q 15 (by decide)
      · simpa [Nd.ser] using q 5 (by decide)
      · simpa [Nd.ser] using q 12 (by decide)
      · have s1 := sa.cons.2.cons.2
        rw [List.append_assoc] at s1
        have s2 := s1.app.2
        have hl : i + 1 + 1 + ((Nd.bin 1 (.loc s0 1) (.const 9223372036854775808)).ser ++
            (Nd.bin 1 (.loc s0' 1) (.const 9223372036854775808)).ser).length = i + 16 := by simp [Nd.ser]
        rw [hl] at s2; exact s2
    · simp at h
  · simp at h

theorem ser_hd {X : Buf} {j : Nat} {e : Nd} (h : SerAt X j e.ser) : tg X j = e.ser.headD 0 := by
  have hl : 0 < e.ser.length := by cases e <;> simp [Nd.ser]
  have := h 0 hl; simpa [List.getD_eq_getElem?_getD, List.head?_eq_getElem?] using this
theorem ser_bin {e : Nd} (h : e.ser.headD 0 = 3) : ∃ op a b, e = .bin op a b := by
  cases e <;> simp [Nd.ser] at h ⊢
theorem ser_loc {e : Nd} (h : e.ser.headD 0 = 2) : ∃ s w, e = .loc s w := by
  cases e <;> simp [Nd.ser] at h ⊢
theorem ser_const {e : Nd} (h : e.ser.headD 0 = 1) : ∃ u, e = .const u := by
  cases e <;> simp [Nd.ser] at h ⊢

/-- one operand of a signed IF: `bin 1 (loc s 1) (const 2^63)` at word j (words j..j+6 as Gen's pattern) -/
theorem sig_op {X : Buf} {j p : Nat} {a : Nd} (sa : SerAt X j a.ser) (na : NB p a) (h0 : tg X j = 3) (h1 : tg X (j + 1) = 1)
    (h2 : tg X (j + 2) = 2) (h4 : tg X (j + 4) = 1) (h5 : tg X (j + 5) = 1) (h6 : tg X (j + 6) = g_997) :
    ∃ s, a = .bin 1 (.loc s 1) (.const 9223372036854775808) := by
  obtain ⟨op, a1, a2, rfl⟩ := ser_bin (by rw [← ser_hd sa, h0])
  simp only [Nd.ser] at sa
  obtain ⟨-, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨sA, sB⟩ := sa2.app
  obtain ⟨nop, n1, n2⟩ := na
  have eop : op = 1 := toU32_inj nop (by decide) (by rw [← t1, show j + 1 = j + 1 from rfl, h1]; rfl)
  obtain ⟨s, w, rfl⟩ := ser_loc (by rw [← ser_hd sA, show j + 1 + 1 = j + 2 by omega, h2])
  simp only [Nd.ser] at sA
  have tw := (sA.cons.2.cons.2.cons).1
  obtain ⟨-, nw⟩ := n1
  have ew : w = 1 := toU32_inj nw (by decide) (by rw [← tw, show j + 1 + 1 + 1 + 1 = j + 4 by omega, h4]; rfl)
  have hB : SerAt X (j + 5) a2.ser := by
    have := sB; simp only [Nd.ser, List.length_cons, List.length_nil] at this
    rwa [show j + 1 + 1 + (0 + 1 + 1 + 1) = j + 5 by omega] at this
  obtain ⟨u, rfl⟩ := ser_const (by rw [← ser_hd hB, h5])
  simp only [Nd.ser] at hB
  have tu := (hB.cons.2.cons).1
  rw [show j + 5 + 1 = j + 6 by omega, h6] at tu
  subst eop ew
  exact ⟨s, by rw [← tu]; rfl⟩

/-- A2': Gen's pattern at a resolved IF node means the node is a signed IF (so `sigS` and `SPat` agree) -/
theorem spat_sig {X : Buf} {i p c : Nat} {a b t e : Nd} (sa : SerAt X i (Nd.ite c a b t e).ser)
    (nb : NB p (Nd.ite c a b t e)) (hs : SPat X i) : ∃ s s', sigS c a b = some (s, s') := by
  obtain ⟨p1, p2, p3, p4, p6, p7, p8, p9, p10, p11, p13, p14, p15⟩ := hs
  simp only [Nd.ser] at sa
  obtain ⟨-, sa1⟩ := sa.cons
  obtain ⟨t1, sa2⟩ := sa1.cons
  obtain ⟨sa3, -⟩ := sa2.app
  obtain ⟨sa4, -⟩ := sa3.app
  obtain ⟨saA, saB⟩ := sa4.app
  obtain ⟨nc, na, nb', -, -⟩ := nb
  have ec : c = 2 := toU32_inj nc (by decide) (by rw [← t1, show i + 1 = i + 1 from rfl, p1]; rfl)
  rw [show i + 1 + 1 = i + 2 by omega] at saA saB
  obtain ⟨s, rfl⟩ := sig_op saA na p2 (by rw [show i + 2 + 1 = i + 3 by omega]; exact p3)
    (by rw [show i + 2 + 2 = i + 4 by omega]; exact p4) (by rw [show i + 2 + 4 = i + 6 by omega]; exact p6)
    (by rw [show i + 2 + 5 = i + 7 by omega]; exact p7) (by rw [show i + 2 + 6 = i + 8 by omega]; exact p8)
  have hl : (Nd.bin 1 (.loc s 1) (.const 9223372036854775808)).ser.length = 7 := by simp [Nd.ser]
  rw [hl, show i + 2 + 7 = i + 9 by omega] at saB
  obtain ⟨s', rfl⟩ := sig_op saB nb' p9 (by rw [show i + 9 + 1 = i + 10 by omega]; exact p10)
    (by rw [show i + 9 + 2 = i + 11 by omega]; exact p11) (by rw [show i + 9 + 4 = i + 13 by omega]; exact p13)
    (by rw [show i + 9 + 5 = i + 14 by omega]; exact p14) (by rw [show i + 9 + 6 = i + 15 by omega]; exact p15)
  subst ec
  exact ⟨s, s', by simp [sigS]⟩

/-- **the words of `free` are Gen's pattern, and only they are** -/
theorem free_fpat {X : Buf} {i s w j : Nat} {v b : Nd} (sa : SerAt X i (Nd.letE s w v b).ser) (hf : frV w v = some j) :
    FPat X i ∧ tg X (i + 6) = j.toUInt64 ∧ SerAt X (i + 8) b.ser := by
  obtain ⟨rfl, rfl⟩ := frV_some hf
  have q := fun k => sa k
  simp only [Nd.ser, serL, List.length_cons, List.length_append, List.length_nil] at q
  refine ⟨⟨q 2 (by omega), q 3 (by omega), q 4 (by omega), q 5 (by omega), q 7 (by omega)⟩, q 6 (by omega), fun k hk => ?_⟩
  have := q (8 + k) (by omega)
  rw [← Nat.add_assoc] at this; rw [this, Nat.add_comm 8 k]; rfl
theorem fpat_free {X : Buf} {i p s w : Nat} {v b : Nd} (sa : SerAt X i (Nd.letE s w v b).ser) (nb : NB p (Nd.letE s w v b))
    (hp : FPat X i) : ∃ j, frV w v = some j := by
  obtain ⟨p2, p3, p4, p5, p7⟩ := hp
  simp only [Nd.ser] at sa
  obtain ⟨t2, sa⟩ := (sa.cons.2.cons.2).cons
  simp only [NB] at nb
  obtain ⟨-, nw, nv, -⟩ := nb
  have ew : w = 1 := toU32_inj nw (by decide) (by rw [← t2, show i + 1 + 1 = i + 2 by omega, p2]; rfl)
  obtain ⟨sV, -⟩ := sa.app
  rw [show i + 1 + 1 + 1 = i + 3 by omega] at sV
  obtain ⟨pn, as, rfl⟩ : ∃ pn as, v = .prim pn as := by
    have h := ser_hd sV; rw [p3] at h; cases v <;> simp [Nd.ser] at h ⊢
  simp only [Nd.ser] at sV
  obtain ⟨t4, sA⟩ := (sV.cons.2).cons
  simp only [NB] at nv
  obtain ⟨np, nl, na⟩ := nv
  have ep : pn = 10 := toU32_inj np (by decide) (by rw [← t4, p4]; rfl)
  subst ew ep
  match as, nl, na, sA with
  | [c], _, na, sA =>
    simp only [serL, List.append_nil] at sA
    rw [show i + 3 + 1 + 1 = i + 5 by omega] at sA
    obtain ⟨j, w', rfl⟩ := ser_loc (by rw [← ser_hd sA, p5])
    simp only [Nd.ser] at sA
    have t7 := (sA.cons.2.cons.2.cons).1
    simp only [NBL, NB] at na
    have ew : w' = 1 := toU32_inj na.1.2 (by decide) (by rw [← t7, show i + 5 + 1 + 1 = i + 7 by omega, p7]; rfl)
    subst ew; exact ⟨j, rfl⟩

/-- the template context agrees with Gen's def context -/
structure SK (S : SC) (K : GenRef.Cx) : Prop where
  p : S.p = K.p.toNat
  T : ∀ n : Nat, n.toUInt64 < bsize K.T → S.T n = (bget K.T n.toUInt64).toNat
  Tb : ∀ n : Nat, n.toUInt64 < bsize K.T → (bget K.T n.toUInt64).toNat < 2 ^ 32
  p251 : K.p < 251
  ns251 : K.ns < 251

theorem Mt.retarget {c : List UInt64} {l : List J} {h X : Nat} (m : Mt c l h [] X) (X' : Nat) : Mt c l h [] X' :=
  ⟨m.1, by simp, fun j hj => ⟨by simp, fun _ => (m.2.2 j hj).2 (by simp)⟩⟩

theorem Mt.len {c : List UInt64} {l : List J} {h : Nat} {E : List Nat} {X : Nat} (m : Mt c l h E X) :
    c.length = l.length := m.1

theorem Mt.at {c : List UInt64} {l : List J} {h h' : Nat} {E : List Nat} {X X' : Nat} (m : Mt c l h E X)
    (e1 : h = h') (e2 : X = X') : Mt c l h' E X' := e1 ▸ e2 ▸ m

theorem Mt.jal1 (A B : Nat) (z : Int) (hA : A < 2 ^ 32) (hB : B < 2 ^ 32) (hz : (B : Int) - (A : Int) = z)
    (h X : Nat) : Mt [jw 0 A B] [.jal 0 z] h [] X := by
  have := Mt.plain [J.jal 0 z] h X
  rw [jw_enc A B hA hB, hz]; simpa using this

theorem toU_lt (n : Nat) (h : n < 2 ^ 32) : n.toUInt64.toNat = n := by simp [Nat.toUInt64]; omega

theorem g86_cases {p : Nat} (hp : p < 2 ^ 64) (h : g86 p.toUInt64 = 1) :
    p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by
  have e : p.toUInt64.toNat = p := by simp [Nat.toUInt64]; omega
  have key : ∀ (a b c : UInt64), a - b < c → a.toNat < b.toNat ∧ 2 ^ 64 + a.toNat - b.toNat < c.toNat ∨ b.toNat ≤ a.toNat ∧ a.toNat - b.toNat < c.toNat := by
    intro a b c hl; rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at hl
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; omega
  unfold g86 at h
  split at h
  · rename_i q; have := key _ _ _ q
    rw [e, show (1 : UInt64).toNat = 1 from rfl, show (9 : UInt64).toNat = 9 from rfl] at this; omega
  · split at h
    · rename_i q; have := key _ _ _ q
      rw [e, show (11 : UInt64).toNat = 11 from rfl, show (3 : UInt64).toNat = 3 from rfl] at this; omega
    · exact absurd h (by decide)

/-- `+ - *` on Nats (g85) -/
theorem g32_nat (o : Buf) (u : UInt64) (pn : Nat) (h : pn = 11 ∨ pn = 12 ∨ pn = 13) (ho : o.length + 50 < 2 ^ 32) :
    g32 o pn.toUInt64 u = o ++ (natT pn o.length).map encG := by
  have hh : ∀ l : Buf, bsize l = l.length.toUInt64 := fun _ => rfl
  have a2 : ∀ k : Nat, k.toUInt64 + 2 = (k + 2).toUInt64 := fun k => by simp [Nat.toUInt64]
  have j : ∀ n k : Nat, n < 2 ^ 32 → n = k + 2 → g13 0 (k.toUInt64 + 2) 2 = encG (.jal 0 (((2 : Nat) : Int) - ((n : Nat) : Int))) := fun n k hn hk => by
    rw [a2, ← hk]; exact g13_enc 0 n 2 (by omega) (by omega)
  rcases h with rfl | rfl | rfl
  · unfold g32 g85 g30
    simp only [natT, popT, hh, g83, bpush, List.append_assoc, List.length_append, List.length_cons, List.length_nil]
    simp (decide := true) only [ite_true, ite_false]
    rw [j (o.length + 7) _ (by omega) (by simp)]
    simp [encG, iu, aluF]
  · unfold g32 g85 g30
    simp only [natT, popT, hh, g83, bpush]
    simp (decide := true) only [ite_true, ite_false]
    simp [encG, iu, aluF]
  · unfold g32 g85 g30
    simp only [natT, popT, hh, g83, bpush, List.append_assoc, List.length_append, List.length_cons, List.length_nil]
    simp (decide := true) only [ite_true, ite_false]
    rw [j (o.length + 8) _ (by omega) (by simp)]
    simp [encG, iu, aluF]

/-- every prim's code (g32) is its template -/
theorem g32_prim (S : SC) (u : UInt64) (pn : Nat) (hp : pn < 2 ^ 64) (h1 : g86 pn.toUInt64 = 1) (o : Buf) (ho : o.length + 50 < 2 ^ 32) :
    g32 o pn.toUInt64 u = o ++ (primT S pn o.length).map encG := by
  have hl : o.length < 2 ^ 32 := by omega
  unfold primT
  rcases g86_cases hp h1 with
    e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> simp only [Nat.reduceEqDiff, or_self, or_false, false_or,
      ite_true, ite_false]
  · exact CallProbe.g32_len o _ (by omega)
  · exact g32_rd o _
  · exact g32_len3 o _ (by omega)
  · exact g32_put o _ (by omega)
  · exact g32_bnew o _ hl
  · exact g32_bsize o _
  · exact g32_bget o _
  · exact g32_bset o _
  · exact g32_bpush o _ (by omega)
  · exact g32_nat o _ 11 (.inl rfl) (by omega)
  · exact g32_nat o _ 12 (.inr (.inl rfl)) (by omega)
  · exact g32_nat o _ 13 (.inr (.inr rfl)) (by omega)

/-! ## the matching theorem -/
end Templates
