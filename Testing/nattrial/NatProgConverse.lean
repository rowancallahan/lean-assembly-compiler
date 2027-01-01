/- NAT-TRIAL: the converse for the hand-made program, **`noStop`** and **`answers`**: if the sum and the product of the input bytes fit in 64 bits (both
only grow, so then every `Nat` of the run fits) and the input has at most 2^20 bytes, the program does not stop at the capacity, and with enough
memory it ends with `m input`. -/
import NatProgProof
import NoStop
open ExprSpec NatTrial NanoMain Proven.Top Proven.Top.Alloc
namespace NatProgProof
theorem fits {n : Nat} (h : n < 2 ^ 64) : ∃ u : UInt64, u.toNat = n ∧ eN n = .w u :=
  ⟨UInt64.ofNat n, UInt64.toNat_ofNat_of_lt' h, (eN_w (UInt64.toNat_ofNat_of_lt' h)).symm⟩

variable {env : List V} {as : List X}
theorem cv {e : X} {r r' : V} (h : Cap.Ev P env e r) (hr : r = r') : Cap.Ev P env e r' := hr ▸ h
theorem bT {c : X} {q q' : Bool} (h : Cap.EvB P env c q) (hq : q = q') : Cap.EvB P env c q' := hq ▸ h
theorem litE {ls k i} (h : k < 2 ^ 64) : Cap.Ev P env (apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]) (eN k) :=
  cv .litU (eN_w (UInt64.toNat_ofNat_of_lt' h))

theorem nadd_ev {x y : Nat} (h : x + y < 2 ^ 64) (hs : Cap.EvL P env as [eN x, eN y]) : Cap.Ev P env (apps (.c "nano_nadd" []) as) (eN (x + y)) := by
  obtain ⟨u, rfl, hu⟩ := fits (n := x) (by omega)
  obtain ⟨w, rfl, hw⟩ := fits (n := y) (by omega)
  rw [hu, hw] at hs
  have e : (u + w).toNat = u.toNat + w.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
  exact .call hs rfl rfl (.lt (.bin rfl (.bv rfl) (.bv rfl)) (.iteF
    (bT (.lt (.bv rfl) (.bv rfl)) (decide_eq_false (by rw [UInt64.lt_iff_toNat_lt, e]; omega))) (.bv (congrArg some (eN_w e)))))

theorem nmul_ev {x y : Nat} (h : x * y < 2 ^ 64) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hs : Cap.EvL P env as [eN x, eN y]) :
    Cap.Ev P env (apps (.c "nano_nmul" []) as) (eN (x * y)) := by
  obtain ⟨u, rfl, hu⟩ := fits hx
  obtain ⟨w, rfl, hw⟩ := fits hy
  rw [hu, hw] at hs
  have e : (u * w).toNat = u.toNat * w.toNat := by rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h
  refine .call hs rfl rfl ?_
  by_cases h1 : u ||| w < 4294967296
  · exact .iteT (bT (.lt (.bin rfl (.bv rfl) (.bv rfl)) .litU) (decide_eq_true h1)) (cv (.bin rfl (.bv rfl) (.bv rfl)) (eN_w e))
  refine .iteF (bT (.lt (.bin rfl (.bv rfl) (.bv rfl)) .litU) (decide_eq_false h1)) ?_
  by_cases h2 : u = 0
  · exact .iteT (bT (.eq (.bv rfl) .litU) (beq_iff_eq.2 h2)) (cv .litU (eN_w (by rw [h2]; simp)))
  · refine .iteF (bT (.eq (.bv rfl) .litU) (beq_eq_false_iff_ne.2 h2)) (.lt (.bin rfl (.bv rfl) (.bv rfl))
      (.iteT (bT (.eq (.bin rfl (.bv rfl) (.bv rfl)) (.bv rfl)) (beq_iff_eq.2 ?_)) (.bv (congrArg some (eN_w e)))))
    have : 0 < u.toNat := Nat.pos_of_ne_zero fun h => h2 (UInt64.toNat_inj.1 h)
    apply UInt64.toNat_inj.1
    rw [UInt64.toNat_div, e, Nat.mul_div_cancel_left _ this]

theorem skip_ev {p b : Nat} (hp : p < 2 ^ 64) (hb : b < 2 ^ 64) (h : NatProg.skip p b < 2 ^ 64) (hs : Cap.EvL P env as [eN p, eN b]) :
    Cap.Ev P env (apps (.c "skip" []) as) (eN (NatProg.skip p b)) := by
  obtain ⟨w, hw, hb'⟩ := fits hb
  unfold NatProg.skip at *
  refine .call hs rfl rfl ?_
  by_cases h0 : b = 0
  · rw [ite_eq_left h0]
    exact .iteT (bT (.eq (.bv (congrArg some hb')) .litU) (beq_iff_eq.2 (UInt64.toNat_inj.1 (hw.trans h0)))) (.bv rfl)
  · rw [ite_eq_right h0] at h ⊢
    exact .iteF (bT (.eq (.bv (congrArg some hb')) .litU) (beq_eq_false_iff_ne.2 fun h => h0 (by rw [← hw, h]; rfl)))
      (nmul_ev h hp hb (.cons (.bv rfl) (.cons (.bv rfl) .nil)))

/-- the sum and the product only grow -/
theorem go_mono : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (a p : Nat), (a ≤ (NatProg.go n x i a p).1) ∧ (p ≤ (NatProg.go n x i a p).2)
  | 0, _, _, _, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | n + 1, x, i, a, p => by
    obtain ⟨h1, h2⟩ := go_mono n x (i + 1) (a + (rd x i).toNat) (NatProg.skip p (rd x i).toNat)
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) h1, Nat.le_trans ?_ h2⟩
    unfold NatProg.skip; split
    · exact Nat.le_refl _
    · exact Nat.le_mul_of_pos_right _ (by omega)

theorem go_ev : ∀ (f : Nat) (env : List V) (as : List X) (n : Nat) (x : List UInt8) (i : UInt64) (a p : Nat), n < f → n < 2 ^ 64 →
    (NatProg.go n x i a p).1 < 2 ^ 64 → (NatProg.go n x i a p).2 < 2 ^ 64 → Cap.EvL P env as [.n f, eN n, .l x, .w i, eN a, eN p] →
    Cap.Ev P env (apps (.c "go" []) as) (.p (eN (NatProg.go n x i a p).1) (eN (NatProg.go n x i a p).2))
  | 0, _, _, _, _, _, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, _, _, 0, x, i, a, p, _, _, _, _, hs =>
    .call hs rfl rfl (.natS (.bv rfl) (.iteT (bT (.eq (.bv rfl) .litU) rfl) (.mk (.bv rfl) (.bv rfl))))
  | f + 1, _, _, n + 1, x, i, a, p, hf, hn, h1, h2, hs => by
    obtain ⟨w, hw, hn'⟩ := fits hn
    have m1 := go_mono (n + 1) x i a p
    have m2 := go_mono n x (i + 1) (a + (rd x i).toNat) (NatProg.skip p (rd x i).toNat)
    refine .call hs rfl rfl (.natS (.bv rfl) (.iteF (bT (.eq (.bv (congrArg some hn')) .litU) (beq_eq_false_iff_ne.2 fun h => ?_)) ?_))
    · rw [h] at hw; simp at hw
    have hr {env : List V} {a b : X} (h : Cap.Ev P env a (.l x)) (h' : Cap.Ev P env b (.w i)) : Cap.Ev P env (apps (.c "rd" []) [a, b]) (eN (rd x i).toNat) :=
      cv (.prim (.cons h (.cons h' .nil)) rfl (.no (by decide) (by decide) (by decide) (by decide))) (eN_w rfl)
    refine go_ev f _ _ n x (i + 1) (a + (rd x i).toNat) (NatProg.skip p (rd x i).toNat) (by omega) (by omega) h1 h2
      (.cons (.bv rfl) (.cons (cv (.bin rfl (.bv (congrArg some hn')) .litU) (eN_w ?_)) (.cons (.bv rfl) (.cons (.bin rfl (.bv rfl) .litU) (.cons
        (nadd_ev (Nat.lt_of_le_of_lt m2.1 h1) (.cons (.bv rfl) (.cons (hr (.bv rfl) (.bv rfl)) .nil))) (.cons
        (skip_ev (Nat.lt_of_le_of_lt m1.2 h2) (rd x i).toNat_lt (Nat.lt_of_le_of_lt m2.2 h2) (.cons (.bv rfl) (.cons (hr (.bv rfl) (.bv rfl)) .nil))) .nil))))))
    have : (UInt64.ofNat 1) ≤ w := by rw [UInt64.le_iff_toNat_le, hw]; simp
    rw [UInt64.toNat_sub_of_le _ _ this, hw]; rfl

/-- a list term with room for `j` more bytes: at most 17 in all, far below the capacity -/
def S (env : List V) (a : X) (o : List UInt8) (j : Nat) : Prop := (Cap.Ev P env a (.l o)) ∧ (o.length + j ≤ 17)
theorem S.ev {a : X} {o : List UInt8} (h : S env a o 0) : Cap.Ev P env a (.l o) := h.1
theorem S.first {a : X} {b : UInt64} (h : Cap.Ev P env a (.l (put [] b))) : S env a (put [] b) 16 := ⟨h, Nat.le_refl _⟩

theorem put_ev {o : List UInt8} {n k k' j : Nat} {a b i : X} {ls : List Nat} (h : S env a o (j + 1)) (hb : Cap.Ev P env b (eN n)) (hn : n < 2 ^ 64)
    (hk : k < 2 ^ 64) (hk' : k = k') :
    S env (apps (.c "put" []) [a, apps (.c "byte" []) [b, apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]]]) (put o (NatProg.byte n k')) j := by
  subst hk'
  obtain ⟨u, rfl, hu⟩ := fits hn
  obtain ⟨w, hw, hk2⟩ := fits hk
  rw [hu] at hb
  have e : u / w % UInt64.ofNat 256 = NatProg.byte u.toNat k := by
    apply UInt64.toNat_inj.1
    unfold NatProg.byte
    rw [UInt64.toNat_mod, UInt64.toNat_div, hw]
    exact (UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))).symm
  refine ⟨.prim (.cons h.1 (.cons (cv (.call (.cons hb (.cons (cv (litE hk) hk2) .nil)) rfl rfl (.bin rfl (.bin rfl (.bv rfl) (.bv rfl)) .litU)) (congrArg V.w e)) .nil)) rfl (.put (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h.2) (by decide))), ?_⟩
  have := h.2; simp only [put, List.length_append, List.length_singleton]; omega

/-- if the sum and the product fit, the program has the value `m x`, and it is reached within the capacity -/
theorem value (x : List UInt8) (hx : x.length < 2 ^ 64 - 1) (h1 : (NatProg.go x.length x 0 0 1).1 < 2 ^ 64) (h2 : (NatProg.go x.length x 0 0 1).2 < 2 ^ 64) :
    Cap.Ev P [.l x] mainX (.l (NatProg.m x)) := by
  have hl : x.length < 2 ^ 64 - 1 := hx
  refine .call (.cons (.bv rfl) .nil) rfl rfl (.cases (go_ev _ _ _ x.length x 0 0 1 hl (by omega) h1 h2
    (.cons .litN (.cons (cv (.prim (.cons (.bv rfl) .nil) rfl (.len (by omega))) (eN_w (UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le hx (by decide))))) (.cons (.bv rfl) (.cons .litU (.cons (litE (by decide)) (.cons (litE (by decide)) .nil))))))) ?_)
  generalize hg : NatProg.go x.length x 0 0 1 = g at *
  refine cv (r := .l (let c : Nat := if g.1 < g.2 then 1 + 0 else 0 + 0
      let o := put [] c.toUInt64
      let o := put (put (put (put o (NatProg.byte g.1 (2^56))) (NatProg.byte g.1 (2^48))) (NatProg.byte g.1 (2^40))) (NatProg.byte g.1 (2^32))
      let o := put (put (put (put o (NatProg.byte g.1 (2^24))) (NatProg.byte g.1 (2^16))) (NatProg.byte g.1 (2^8))) (NatProg.byte g.1 (2^0))
      let o := put (put (put (put o (NatProg.byte g.2 (2^56))) (NatProg.byte g.2 (2^48))) (NatProg.byte g.2 (2^40))) (NatProg.byte g.2 (2^32))
      put (put (put (put o (NatProg.byte g.2 (2^24))) (NatProg.byte g.2 (2^16))) (NatProg.byte g.2 (2^8))) (NatProg.byte g.2 (2^0)))) ?_
    (by unfold NatProg.m; rw [hg])
  refine .lt (a := .w (if g.1 < g.2 then 1 + 0 else 0 + 0 : Nat).toUInt64) ?_ (S.ev (put_ev (k' := 2 ^ 0) (put_ev (k' := 2 ^ 8) (put_ev (k' := 2 ^ 16) (put_ev (k' := 2 ^ 24) (put_ev (k' := 2 ^ 32) (put_ev (k' := 2 ^ 40) (put_ev (k' := 2 ^ 48) (put_ev (k' := 2 ^ 56) (put_ev (k' := 2 ^ 0) (put_ev (k' := 2 ^ 8) (put_ev (k' := 2 ^ 16) (put_ev (k' := 2 ^ 24) (put_ev (k' := 2 ^ 32) (put_ev (k' := 2 ^ 40) (put_ev (k' := 2 ^ 48) (put_ev (k' := 2 ^ 56) (S.first (.prim (.cons .nil (.cons (.bv rfl) .nil)) rfl (.put (by decide)))) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h1 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)) (.bv rfl) h2 (by decide) (by decide)))
  obtain ⟨u, hu, hu'⟩ := fits h1
  obtain ⟨w, hw, hw'⟩ := fits h2
  have hc : Cap.EvB P [eN g.2, eN g.1, .l x] (apps (.c "LT.lt" [0]) [U, .c "instLTUInt64" [], .bv 1, .bv 0]) (decide (u < w)) :=
    .lt (.bv (congrArg some hu')) (.bv (congrArg some hw'))
  have e : (u < w) ↔ g.1 < g.2 := by rw [UInt64.lt_iff_toNat_lt, hu, hw]
  by_cases h : g.1 < g.2
  · rw [ite_eq_left h]
    exact .iteT (bT hc (decide_eq_true (e.2 h))) (cv (nadd_ev (x := 1) (y := 0) (by decide) (.cons (litE (by decide)) (.cons (litE (by decide)) .nil))) (eN_w (by decide)).symm)
  · rw [ite_eq_right h]
    exact .iteF (bT hc (decide_eq_false fun h' => h (e.1 h'))) (cv (nadd_ev (x := 0) (y := 0) (by decide) (.cons (litE (by decide)) (.cons (litE (by decide)) .nil))) (eN_w (by decide)).symm)

/-- **no needless stop**: if the sum and the product fit in 64 bits, the reference semantics does not stop at the capacity -/
theorem noStop (x : List UInt8) (hx : x.length < 2 ^ 64 - 1) (h1 : (NatProg.go x.length x 0 0 1).1 < 2 ^ 64) (h2 : (NatProg.go x.length x 0 0 1).2 < 2 ^ 64) :
    NoCap N.src x := noCap_of N.reads (Nat.lt_of_lt_of_le hx (by decide)) (value x hx h1 h2)

/-- its text has no `+` and no `*` on `Nat`s: the numbers are words, with a check at every operation -/
theorem noNat : UsesNat N.src = false := by decide +kernel

/-- **the program answers**: for every machine and every compiler with `CompileOutcome`, a correctly started run whose sum and product fit in 64 bits,
with the work memory it needs and room for the output, ends normally with exactly `m input` -/
theorem answers (machine : Machine) (ld : machine.State → Call → List UInt8 → List UInt8 → Prop) (compile : SrcC → Option CompiledA)
    (H : CompileOutcome machine ld compile) (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call)
    (hr : (compile (SrcC.mk N.src) = some compiled) ∧ (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input))
    (hsize : input.length < 2 ^ 64 - 1)   -- the loop's index reaches the length plus one
    (h1 : (NatProg.go input.length input 0 0 1).1 < 2 ^ 64) (h2 : (NatProg.go input.length input 0 0 1).2 < 2 ^ 64)
    (hmem : memoryNeeded compiled input ≤ call.workLength) (hout : (NatProg.m input).length ≤ call.outputLength) :
    ∃ finishState, EndsWith machine startState call (NatProg.m input) finishState := by
  rcases correct.2 machine ld compile H compiled input startState call hr with h | h | h | ⟨-, h | h⟩
  · exact absurd h.1 (Nat.not_lt.2 hmem)
  · exact absurd (noBig_of fun h' => absurd (noNat.symm.trans h') (by decide)) h.1
  · exact absurd (noStop input hsize h1 h2) h.1
  · exact absurd h.1 (Nat.not_lt.2 hout)
  · exact h.2
end NatProgProof
#print axioms NatProgProof.noStop
#print axioms NatProgProof.answers
