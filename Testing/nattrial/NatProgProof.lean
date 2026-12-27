/- NAT-TRIAL, step 3: NatProg.nano computes NatProg.m, or stops. By hand. -/
import NatLemmas
import NatProg
open ExprSpec NatTrial
namespace NatProgProof
nano_defs N "NatProg.nano"
noncomputable abbrev P : Prog := progOf N.table
theorem H : HasLib P := ⟨rfl, rfl⟩

variable {env : List V} {as : List X}
theorem one {e : X} {v : V} (h : PEv P env e v) : PEvL P env [e] [v] := .cons h .nil
theorem two {e e' : X} {v v' : V} (h : PEv P env e v) (h' : PEv P env e' v') : PEvL P env [e, e'] [v, v'] := .cons h (.cons h' .nil)

theorem ev_skip {p b : Nat} (h : PEvL P env as [eN p, eN b]) : PEv P env (apps (.c "skip" []) as) (eN (NatProg.skip p b)) :=
  .call h rfl rfl (iteW (eqN (x := b) (y := 0) (.bv rfl) (litN (by decide)))
    (fun hq => conv (.bv rfl) (congrArg eN (by unfold NatProg.skip; rw [ite_eq_left (eq_of_beq hq)])))
    fun hq => conv (nmul H rfl (two (.bv rfl) (.bv rfl))) (congrArg eN (by unfold NatProg.skip; rw [ite_eq_right (ne_of_beq_false hq)])))

theorem ev_rd {x : List UInt8} {i : UInt64} {a b : X} (h : PEv P env a (.l x)) (h' : PEv P env b (.w i)) :
    PEv P env (apps (.c "rd" []) [a, b]) (.w (rd x i)) := .prim (two h h') rfl

theorem two4 {a b c : X} {u v w : V} (h1 : PEv P env a u) (h2 : PEv P env b v) (h3 : PEv P env c w) : PEvL P env [a, b, c] [u, v, w] := .cons h1 (two h2 h3)

/-- the loop: `f` is nano's own counter (2^64 - 1 at the start; if it ran out, the program would stop) -/
theorem ev_go : ∀ (f : Nat) (env : List V) (as : List X) (n : Nat) (x : List UInt8) (i : UInt64) (a p : Nat),
    PEvL P env as [.n f, eN n, .l x, .w i, eN a, eN p] →
    PEv P env (apps (.c "go" []) as) (.p (eN (NatProg.go n x i a p).1) (eN (NatProg.go n x i a p).2))
  | 0, _, _, _, _, _, _, _, h => .call h rfl rfl (.natZ (.bv rfl) (NoEv.any (NoEv.lt (noEv fun _ => trap H.push H.trap (one .litU)))))
  | f + 1, _, _, n, x, i, a, p, h => by
    refine .call h rfl rfl (.natS (.bv rfl) (iteW (eqN (x := n) (y := 0) (.bv rfl) (litN (by decide))) (fun hq => ?_) fun hq => ?_))
    · cases eq_of_beq hq; exact .mk (.bv rfl) (.bv rfl)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := ne_of_beq_false hq; omega⟩
      have hk : k + 1 - 1 = k := rfl
      exact ev_go f _ _ k x (i + 1) (a + (rd x i).toNat) (NatProg.skip p (rd x i).toNat)
        (.cons (.bv rfl) (.cons (pred (.bv rfl)) (.cons (.bv rfl) (two4 (.bin rfl (.bv rfl) .litU)
          (nadd H rfl (two (.bv rfl) (ofU (ev_rd (.bv rfl) (.bv rfl)))))
          (ev_skip (two (.bv rfl) (ofU (ev_rd (.bv rfl) (.bv rfl)))))))))

theorem ev_byte {n k : Nat} (h : PEvL P env as [eN n, eN k]) : PEv P env (apps (.c "byte" []) as) (.w (NatProg.byte n k)) :=
  .call h rfl rfl (toU (isW_bin (by decide)) (modN (divN (.bv rfl) (.bv rfl)) (litN (by decide))))

theorem ev_put {o : List UInt8} {n k k' : Nat} {a b i : X} {ls : List Nat} (h : PEv P env a (.l o)) (hb : PEv P env b (eN n)) (hk : k < 2 ^ 64) (hk' : k = k') :
    PEv P env (apps (.c "put" []) [a, apps (.c "byte" []) [b, apps (.c "OfNat.ofNat" ls) [.c "UInt64" [], .nat k, i]]]) (.l (put o (NatProg.byte n k'))) :=
  hk' ▸ .prim (two h (ev_byte (two hb (litN hk)))) rfl

/-- **nano's table: every value of a run below the capacity is Lean's `m`** -/
theorem ev_m (x : List UInt8) : PEv P [.l x] mainX (.l (NatProg.m x)) := by
  refine .call (one (.bv rfl)) rfl rfl (.cases (ev_go _ _ _ x.length x 0 0 1
    (.cons .litN (.cons (lenN (.bv rfl)) (.cons (.bv rfl) (two4 .litU (litN (by decide)) (litN (by decide))))))) ?_)
  generalize hg : NatProg.go x.length x 0 0 1 = g
  refine conv (r := .l (let c : Nat := if g.1 < g.2 then 1 + 0 else 0 + 0
      let o := put [] c.toUInt64
      let o := put (put (put (put o (NatProg.byte g.1 (2^56))) (NatProg.byte g.1 (2^48))) (NatProg.byte g.1 (2^40))) (NatProg.byte g.1 (2^32))
      let o := put (put (put (put o (NatProg.byte g.1 (2^24))) (NatProg.byte g.1 (2^16))) (NatProg.byte g.1 (2^8))) (NatProg.byte g.1 (2^0))
      let o := put (put (put (put o (NatProg.byte g.2 (2^56))) (NatProg.byte g.2 (2^48))) (NatProg.byte g.2 (2^40))) (NatProg.byte g.2 (2^32))
      put (put (put (put o (NatProg.byte g.2 (2^24))) (NatProg.byte g.2 (2^16))) (NatProg.byte g.2 (2^8))) (NatProg.byte g.2 (2^0)))) ?_
    (by unfold NatProg.m; rw [hg])
  refine .lt (a := .w (if g.1 < g.2 then 1 + 0 else 0 + 0 : Nat).toUInt64) ?_ (ev_put (k' := 2 ^ 0) (ev_put (k' := 2 ^ 8) (ev_put (k' := 2 ^ 16) (ev_put (k' := 2 ^ 24) (ev_put (k' := 2 ^ 32) (ev_put (k' := 2 ^ 40) (ev_put (k' := 2 ^ 48) (ev_put (k' := 2 ^ 56) (ev_put (k' := 2 ^ 0) (ev_put (k' := 2 ^ 8) (ev_put (k' := 2 ^ 16) (ev_put (k' := 2 ^ 24) (ev_put (k' := 2 ^ 32) (ev_put (k' := 2 ^ 40) (ev_put (k' := 2 ^ 48) (ev_put (k' := 2 ^ 56) (.prim (two .nil (.bv rfl)) rfl) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide)) (.bv rfl) (by decide) (by decide))
  refine iteW (ltN (.bv rfl) (.bv rfl)) (fun hq => ?_) fun hq => ?_
  · rw [ite_eq_left (of_decide_eq_true hq)]; exact conv (nadd H rfl (two (litN (by decide)) (litN (by decide)))) (eN_w (by decide)).symm
  · rw [ite_eq_right (of_decide_eq_false hq)]; exact conv (nadd H rfl (two (litN (by decide)) (litN (by decide)))) (eN_w (by decide)).symm

/-- **for the hand-made program**: the right answer or a visible stop. That nano's front end reads the text as this table is a hypothesis here, checked by running `emitXs` -/
theorem correct (h : emitXs N.src = .ok N.table) : (Trial.CodeComputes N.src NatProg.m) ∧ (RightOrStops N.src NatProg.m) :=
  ⟨codeComputes ev_m h, rightOrStops ev_m h⟩
end NatProgProof
#print axioms NatProgProof.correct
