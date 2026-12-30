/- The node theorem for ALL outcomes (`runVO` / `runTO` / `runLO`): for every node Gen compiles, its code meets the
success contract (`EVHwS` / `EVHtS`, for the Option semantics `sv` / `st`) and, for every failure kind of the kinded
semantics `svF` / `stF` (cap: stub word 6, room: stub word 1), reaches that kind's stub with `IG`.  The two halves are
packaged as `EVO` / `EVOt` / `DefO` (fields `ok`, `fail`); the fragment rules stay separate (EVS* for success, CapRun /
RoomRun for failure) and are combined here, in ONE induction on the node.  Global facts: `RunCxS` (EVSRun) and `OCx`. -/
import Nano.Run.RoomRun
import Nano.Run.AllocEV
import Nano.Run.EVSRun
import Nano.Run.GrpRun
namespace Templates
open CallProbe SimW SafeRun ParSpec

theorem leafF_ne {fk : Fail} (hr : fk ≠ .room) (V : Env → UInt64) (env : Env) (sp : Nat) (H : Hp) :
    leafF V env sp H ≠ .error fk := by
  unfold leafF; split <;> simp; exact fun e => hr e.symm

theorem localF_ne {fk : Fail} (hr : fk ≠ .room) : ∀ (w k : Nat) (env : Env) (sp : Nat) (H : Hp), localF k w env sp H ≠ .error fk
  | 0, k, env, sp, H => by simp [localF, nilF]
  | w + 1, k, env, sp, H => by
    simp only [localF, pairF]
    intro h
    rcases bind_cap h with h1 | ⟨r, _, h2⟩
    · exact leafF_ne hr _ _ _ _ h1
    rcases bind_cap h2 with h3 | ⟨_, _, h4⟩
    · exact localF_ne hr w (k + 1) env _ _ h3
    · simp at h4

theorem localF_stable : ∀ (w k : Nat) (env env' : Env) (sp : Nat) (H : Hp), (∀ j, k ≤ j ∧ j < k + w → env j = env' j) →
    localF k w env sp H = localF k w env' sp H
  | 0, k, env, env', sp, H, _ => rfl
  | w + 1, k, env, env', sp, H, h => by
    simp only [localF, pairF, leafF]
    rw [h k ⟨Nat.le_refl _, by omega⟩]
    split
    · simp only [Except.bind]
      rw [localF_stable w (k + 1) env env' _ _ (fun j hj => h j ⟨by omega, by omega⟩)]
    · rfl

/-- BPUSH for any kind: `cap` is its full-buffer exit (word 6), it never fails with `room` -/
theorem fin2_bpushK {KL : LayW} {fk : Fail} {tg : Nat} {C : List J} {q : Nat} {Inv G : St → Prop} {hb E0 pI : Nat}
    (hk : fk ≠ .stuck) (t6 : fk = .cap → tg = 6) (hI : InvOKH hb pI Inv) (hG : ∀ s, Inv s → G s)
    (hC : At C q (bpushT 6 q)) (h6 : 6 < C.length) (hC18 : C.length < 2 ^ 18) (he : E0 < 2 ^ 62) :
    Fin2Cap fk tg KL C q Inv G hb E0 (bpushFF hb) := by
  cases fk with
  | cap => rw [t6 rfl]; exact fin2Cap_bpush hI hG hC h6 hC18 he
  | stuck => exact absurd rfl hk
  | room =>
    intro s2 H2 _ _ _ _ _ _ h
    exfalso; revert h; unfold bpushFF; split
    · simp
    · split
      · exact ofO_ne_cap (by decide) _
      · simp

/-- the capacity side of the global facts: callees' kinded semantics and their cap contracts -/
structure CapCx (fk : Fail) (tg : Nat) (K : SC) (C : List J) (IG : St → Prop) (E0 : Nat) (fsX : Nat → SemDX) (KL : LayW) : Prop where
  hf : ∀ n, K.fs n = oD (fsX n)
  defs : ∀ id, id < K.nd → CapD fk tg KL C (K.T id) (K.npwOf id) IG K.hb E0 (fsX id)
  h6 : 6 < C.length
  hk : fk ≠ .stuck
  t1 : fk = .room → tg = 1
  kap : K.κ < 2 ^ 40
  hb2k : 2048 ≤ K.hb
  t6 : fk = .cap → tg = 6

section runCap
variable {K : SC} {C : List J} {IG : St → Prop} {E0 : Nat} {c28 : UInt64} {KL : LayW} {fsX : Nat → SemDX} {fk : Fail}
  {tg : Nat}

theorem ovS (Y : CapCx fk tg K C IG E0 fsX KL) (e : Nd) : oW (svF K fsX e) = sv K e := oW_sv K fsX Y.hf e
theorem otS (Y : CapCx fk tg K C IG E0 fsX KL) (e : Nd) : oT (stF K fsX e) = st K e := oT_st K fsX Y.hf e
theorem olS (Y : CapCx fk tg K C IG E0 fsX KL) (cs : List Nd) : oW (svLF K fsX cs) = svL K cs := oW_svL K fsX Y.hf cs

end runCap

/-! ## the outcome contracts: success and every failure kind of one fragment -/

/-- a tail fragment may read and write more (as `EVHwS.mono`) -/
theorem EVHtS.mono {KL : LayW} {C : List J} {pc p nl hb E0 w X Hd : Nat} {Inv : St → Prop} {R W R' W' : Nat → Prop}
    {S : SemT} (h : EVHtS KL C pc p nl Inv hb E0 R W w X Hd S) (hR : ∀ k, R k → R' k) (hW : ∀ k, W k → W' k) :
    EVHtS KL C pc p nl Inv hb E0 R' W' w X Hd S where
  stable := fun env env' sp H hk => h.stable env env' sp H (fun k q => hk k (hR k q))
  exit := fun s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS => by
    obtain ⟨s', env', r, I, z, p31, l, m, e8, F, ag, hRl, hA, u, mm⟩ := h.exit s env H vs H' I0 z0 F0 O0 R0 L0 A0 hS
    exact ⟨s', env', r, I, z, p31, l, m, e8, F, fun k hk => ag k (fun q => hk (hW k q)), hRl, hA, u,
      fun a ha hw => mm a ha (fun k hk q => hw k hk (hW k q))⟩
  cont := fun s env H st H' I0 z0 F0 O0 R0 L0 A0 hS => by
    obtain ⟨s', env', r, I, z, p31, l, e8, F, ag, hRl, hA, mm⟩ := h.cont s env H st H' I0 z0 F0 O0 R0 L0 A0 hS
    exact ⟨s', env', r, I, z, p31, l, e8, F, fun k hk => ag k (fun q => hk (hW k q)), hRl, hA,
      fun a ha hw => mm a ha (fun k hk q => hw k hk (q.elim (fun q => .inl (hW k q)) .inr))⟩

/-- **a value fragment, all outcomes**: `ok` — the success contract for the Option semantics `S`; `fail` — for every
failure kind of the kinded semantics `SX` (cap, room), a safe run to that kind's stub word -/
structure EVO (KL : LayW) (C : List J) (pc len p nl : Nat) (Inv G : St → Prop) (hb E0 : Nat) (R W : Nat → Prop)
    (w : Nat) (S : SemW) (SX : SemWX) : Prop where
  ok : EVHwS KL C pc len p nl Inv hb E0 R W w S
  fail : ∀ fk, fk ≠ .stuck → CapW fk (stubW fk) KL C pc p nl Inv G hb E0 R SX

/-- a tail fragment, all outcomes -/
structure EVOt (KL : LayW) (C : List J) (pc p nl : Nat) (Inv G : St → Prop) (hb E0 : Nat) (R W : Nat → Prop)
    (w X Hd : Nat) (S : SemT) (SX : SemTX) : Prop where
  ok : EVHtS KL C pc p nl Inv hb E0 R W w X Hd S
  fail : ∀ fk, fk ≠ .stuck → CapT fk (stubW fk) KL C pc p nl Inv G hb E0 R SX

/-- a def, all outcomes -/
structure DefO (KL : LayW) (C : List J) (f p q : Nat) (IG : St → Prop) (hb E0 : Nat)
    (Sd : List UInt64 → Nat → Hp → Option (List UInt64 × Hp)) (SdX : SemDX) : Prop where
  ok : DefXS KL C f p q IG hb E0 Sd
  fail : ∀ fk, fk ≠ .stuck → CapD fk (stubW fk) KL C f p IG hb E0 SdX

/-- the failure side of the global facts, for every kind: callees' kinded semantics and their failure contracts -/
structure OCx (K : SC) (C : List J) (IG : St → Prop) (E0 : Nat) (fsX : Nat → SemDX) (KL : LayW) : Prop where
  hf : ∀ n, K.fs n = oD (fsX n)
  defs : ∀ id, id < K.nd → ∀ fk, fk ≠ .stuck → CapD fk (stubW fk) KL C (K.T id) (K.npwOf id) IG K.hb E0 (fsX id)
  h6 : 6 < C.length
  kap : K.κ < 2 ^ 40
  hb2k : 2048 ≤ K.hb

theorem OCx.cx {K : SC} {C : List J} {IG : St → Prop} {E0 : Nat} {fsX : Nat → SemDX} {KL : LayW}
    (Y : OCx K C IG E0 fsX KL) (fk : Fail) (hk : fk ≠ .stuck) : CapCx fk (stubW fk) K C IG E0 fsX KL :=
  ⟨Y.hf, fun id h => Y.defs id h fk hk, Y.h6, hk, fun e => by subst e; rfl, Y.kap, Y.hb2k, fun e => by subst e; rfl⟩

section runO
variable {K : SC} {C : List J} {IG : St → Prop} {E0 : Nat} {c28 : UInt64} {KL : LayW} {fsX : Nat → SemDX}

/- **The node theorem, all outcomes** (`runVO` / `runTO` / `runLO`): one induction on the node; each case derives the
node's side conditions once, then gives the success contract and, for every failure kind, the failure contract. -/

/-- a list of operands that is not empty has a word, so its last word is in t0 -/
theorem okL_pos : ∀ (cs : List Nd) (m : Nat), OkL K (cs.drop m) →
    0 < wdL K (cs.drop m) ∨ (lnR K cs m = 0 ∧ wdL K (cs.drop m) = 0 ∧ svL K (cs.drop m) = nilS)
  | [], m, _ => .inr (by simp [lnR, wdL, svL])
  | _ :: cs, m + 1, h => by simpa only [List.drop_succ_cons, lnR] using okL_pos cs m h
  | c :: cs, 0, h => .inl (by simp only [List.drop_zero, OkL, wdL] at h ⊢; omega)

/-- **an operand list**: the group (one room check), then the other operands' run `r2` -/
theorem grpO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) {cs : List Nd} {h : Nat} (hok : OkL K cs) (hop : OpL cs)
    (hC : At C h (tmL K cs h)) (hl : h + lnL K cs < C.length)
    (r2 : EVO KL C (h + grpL (ldW PushW.cap cs)) (lnR K cs (ldN PushW.cap cs)) K.p K.nl (IGp IG E0 K.p) IG K.hb E0
      (rdL (cs.drop (ldN PushW.cap cs))) (wrL K.p (cs.drop (ldN PushW.cap cs))) (wdL K (cs.drop (ldN PushW.cap cs)))
      (svL K (cs.drop (ldN PushW.cap cs))) (svLF K fsX (cs.drop (ldN PushW.cap cs)))) :
    EVO KL C h (lnL K cs) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rdL cs) (wrL K.p cs) (wdL K cs) (svL K cs) (svLF K fsX cs) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := ld_side K cs PushW.cap hok hop
  obtain ⟨s1, s2⟩ := svLF_ld K fsX cs PushW.cap
  have hb : (ldW PushW.cap cs).length ≤ 250 := by unfold PushW.cap at b1 ⊢; omega
  have g := grpX (KL := KL) (E0 := E0) (nl := K.nl) X.hI X.nl251 hb b2 hC.left
  have hl' : h + grpL (ldW PushW.cap cs) < C.length := by unfold lnL at hl; omega
  constructor
  · have r := pairX g r2.ok (fun _ _ q => q) (okL_pos cs _ b6)
    rw [← olS (Y0.cx .cap (by decide)) (cs.drop _), ← oW_pair, ← s1, olS (Y0.cx .cap (by decide)) cs, ← s2] at r
    exact r.mono (fun k q => q.elim (b3 k) (b4 k)) (fun k q => q.elim False.elim (b5 k))
  · intro fk hk
    rw [s1]
    have h6 := Y0.h6
    exact (pairCap g (grpCap (fk := fk) X.hI (fun _ q => q.1) hb hC.left Y0.hb2k (by omega) X.c18 (by omega)) (r2.fail fk hk)
      (fun _ _ q => q)).mono (fun k q => q.elim (b3 k) (b4 k))

/-- a PRIM's code (Gen's g32) on its operands' fragment `rP` at word h, all outcomes -/
theorem primO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) (pn : Nat) (as : List Nd) (h : Nat)
    (n10 : pn ≠ 10) (oa : OkL K as) (wa : wdL K as = arity pn) (h0 : (pn = 1 ∨ pn = 3 ∨ pn = 5) → as = [])
    (rP : EVO KL C h (lnL K as) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rdL as) (wrL K.p as) (wdL K as) (svL K as)
      (svLF K fsX as))
    (hU : At C (h + lnL K as) (primT K pn (h + lnL K as))) (hl : h + (lnL K as + primLen K pn) < C.length) :
    EVO KL C h (lnL K as + primLen K pn) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rdL as) (wrL K.p as) 1
      (primS K pn (svL K as)) (primSF K pn (svLF K fsX as)) := by
    have _oa := oa
    have hP := rP.ok
    unfold primT at hU
    unfold arity at wa; simp only [n10, or_false] at wa
    unfold primS primSF
    refine ⟨?_, fun fk hk => ?_⟩
    · unfold primLen
      by_cases p13 : pn = 1 ∨ pn = 3
      · have := h0 (p13.elim Or.inl (fun q => Or.inr (Or.inl q))); subst this
        simp only [p13, ite_true] at hU ⊢
        simp only [lnL_nil, rdL, wrL]
        exact (lenX (R := fun _ => False) (W := fun _ => False) X.hI (fun s hs => (X.inpP s hs).2.1)
          (by simpa [lnL_nil] using hU)).mono (fun _ q => q.elim) (fun _ q => q.elim)
      simp only [p13, ite_false] at hU ⊢
      by_cases p5 : pn = 5
      · have := h0 (Or.inr (Or.inr p5)); subst this
        simp only [p5, ite_true] at hU ⊢
        simp only [lnL_nil, rdL, wrL]
        have hj : C[h]? = some (.jal 1 (((16 : Nat) : Int) - (h : Int))) := by simpa [lnL_nil] using hU 0 (by simp)
        refine ((takeX (R := fun _ => False) (W := fun _ => False) (nl := K.nl) (E0 := E0) (KL := KL) X.hI hj X.al.take X.al.lt X.c18
          fun s hs => X.cb s hs.1 _ _ hj).mono (fun _ q => q.elim) (fun _ q => q.elim)).len ?_
        simp
      simp only [p5, ite_false] at hU ⊢
      have n135 : ¬ (pn = 1 ∨ pn = 3 ∨ pn = 5) := by omega
      simp only [n135, ite_false] at wa
      by_cases p26 : pn = 2 ∨ pn = 6
      · simp only [p26, ite_true] at wa ⊢
        unfold primF1
        by_cases p2 : pn = 2
        · simp only [p2, ite_true] at hU ⊢
          exact fin1X X.hI (hP.wid wa) (fin1_rd hU X.inpP X.inwP)
        · have p6 : pn = 6 := by omega
          simp only [p6, ite_true] at hU ⊢
          exact fin1X X.hI (hP.wid wa) (fin1_bsize hU)
      simp only [p26, ite_false] at wa ⊢
      have n2 : pn ≠ 2 := by omega
      have n6 : pn ≠ 6 := by omega
      simp only [n2, n6, ite_false] at hU ⊢
      by_cases p8 : pn = 8
      · simp only [p8, ite_true] at wa hU ⊢
        exact fin3X X.hI (hP.wid wa) (fin3_bset hU)
      simp only [p8, ite_false] at wa hU ⊢
      unfold primF2
      by_cases p7 : pn = 7
      · simp only [p7, ite_true] at hU ⊢
        exact fin2X X.hI (hP.wid wa) (fin2_bget hU)
      · simp only [p7, ite_false] at hU ⊢
        exact fin2X X.hI (hP.wid wa) (fin2_bpush hU)
    · have Y := Y0.cx fk hk
      have cP := rP.fail fk hk
      rw [← olS Y as] at hP
      by_cases p13 : pn = 1 ∨ pn = 3
      · have := h0 (p13.elim Or.inl (fun q => Or.inr (Or.inl q))); subst this
        simp only [p13, ite_true] at hU ⊢
        have h6 := Y.h6
        cases fk with
        | cap => exact noCap (leafF_ne (by decide) _) (fun _ _ _ _ _ => rfl)
        | stuck => exact absurd rfl Y.hk
        | room =>
          rw [Y.t1 rfl]
          exact lenRoom X.hI (fun _ q => q.1) (by simpa [lnL_nil] using hU) (by omega) X.c18
            (by unfold primLen at hl; simp [lnL_nil, p13] at hl ⊢; omega)
      simp only [p13, ite_false] at hU ⊢
      by_cases p5 : pn = 5
      · have := h0 (Or.inr (Or.inr p5)); subst this
        simp only [p5, ite_true] at hU ⊢
        have h6 := Y.h6
        cases fk with
        | cap =>
          refine noCap (fun env sp H => ?_) (fun _ _ _ _ _ => rfl)
          simp only [oneF, takeF]; intro h; have := map_cap h
          cases e : hread K.hb H (H.top - 8) with
          | none => rw [e] at this; cases this
          | some d =>
            simp only [e, ofO, Except.bind] at this; split at this
            · cases e' : takeS K.hb K.κ sp H <;> simp [e'] at this
            · cases e2 : hread K.hb H (H.top - d.toNat) <;> cases e' : takeS K.hb K.κ sp H <;> simp [e2, e'] at this
        | stuck => exact absurd rfl Y.hk
        | room =>
          rw [Y.t1 rfl]
          exact takeRoom X.hI (fun _ q => q.1) (by simpa [lnL_nil] using hU 0 (by simp)) X.al.take X.al.lt Y.kap X.c18
      simp only [p5, ite_false] at hU ⊢
      have n135 : ¬ (pn = 1 ∨ pn = 3 ∨ pn = 5) := by omega
      simp only [n135, ite_false] at wa
      by_cases p26 : pn = 2 ∨ pn = 6
      · simp only [p26, ite_true] at wa ⊢
        exact fin1Cap cP Y.hk
      simp only [p26, ite_false] at wa ⊢
      have n2 : pn ≠ 2 := by omega
      have n6 : pn ≠ 6 := by omega
      simp only [n2, n6, ite_false] at hU ⊢
      by_cases p8 : pn = 8
      · simp only [p8, ite_true] at wa hU ⊢
        exact fin3Cap cP Y.hk
      simp only [p8, ite_false] at wa hU ⊢
      unfold primF2F
      by_cases p7 : pn = 7
      · simp only [p7, ite_true] at hU ⊢
        exact fin2Cap (hP.wid wa) cP (fin2Cap_ofO Y.hk _)
      · simp only [p7, ite_false] at hU ⊢
        exact fin2Cap (hP.wid wa) cP (fin2_bpushK Y.hk Y.t6 X.hI (fun _ q => q.1) hU Y.h6 X.c18 X.e62)

/-- **both operands of a BIN (z = 8) or a compare (z = 16), all outcomes** (Gen's item 13): the left operand's code, then the
right one: a leaf's load (it cannot fail), or its own code and the two pops -/
theorem operO (Y0 : OCx K C IG E0 fsX KL) (X : RunCxS K C IG E0 c28 KL) {a b : Nd} {h z d : Nat}
    (hz : (z = 8 ∧ d = 1) ∨ (z = 16 ∧ d = 0)) (ob : OkV K b) (wa : wd K a = 1) (wb : wd K b = 1)
    (sc : ∀ k, rd b k → ¬ wr K.p a k)
    (rA : EVO KL C h (lnV K a) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rd a) (wr K.p a) (wd K a) (sv K a) (svF K fsX a))
    (hC : At C (h + lnV K a) (rightT K.p b z (tm K b (h + lnV K a))))
    (IB : At C (h + lnV K a) (tm K b (h + lnV K a)) → rightL b z (lnV K b) = lnV K b + 3 →
      EVO KL C (h + lnV K a) (lnV K b) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rd b) (wr K.p b) (wd K b) (sv K b) (svF K fsX b)) :
    EVR KL C h (lnV K a + rightL b z (lnV K b)) K.p K.nl (IGp IG E0 K.p) K.hb E0 (fun k => rd a k ∨ rd b k)
      (fun k => wr K.p a k ∨ wr K.p b k) d (pairS 1 (sv K a) (rightS b (sv K b))) ∧
    ∀ fk, fk ≠ .stuck → CapW fk (stubW fk) KL C h K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (fun k => rd a k ∨ rd b k)
      (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) := by
  have hA := rA.ok.wid wa
  -- a leaf: `n` words of load, value V
  have leaf : ∀ (n : Nat) (V : Env → UInt64), leafR b = some V → rightL b z (lnV K b) = n + (if z = 16 then 1 else 0) →
      LoadX KL C (h + lnV K a) n K.p K.nl K.hb E0 V → (∀ env env', (∀ k, rd b k → env k = env' k) → V env = V env') →
      At C (h + lnV K a + n) (if z = 16 then [.addi 31 31 8] else []) →
      EVR KL C h (lnV K a + rightL b z (lnV K b)) K.p K.nl (IGp IG E0 K.p) K.hb E0 (fun k => rd a k ∨ rd b k)
        (fun k => wr K.p a k ∨ wr K.p b k) d (pairS 1 (sv K a) (rightS b (sv K b))) ∧
      ∀ fk, fk ≠ .stuck → CapW fk (stubW fk) KL C h K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (fun k => rd a k ∨ rd b k)
        (pairF 1 (svF K fsX a) (rightF b (svF K fsX b))) := by
    intro n V hV hn hB hs hD
    rw [hn, rightS_some hV]
    refine ⟨evr_leaf X.hI hz hA hB hs sc hD, fun fk hk => ?_⟩
    rw [← ovS (Y0.cx fk hk) a] at hA
    rw [rightF_some hV]
    exact pairCap hA (rA.fail fk hk) (noCap (fun _ _ _ => by simp) (fun env env' _ _ q => by rw [hs env env' q])) sc
  cases hl : leafJ K.p b with
  | none =>
    have hl0 : leafJ 0 b = none ∧ leafR b = none := by
      revert hl; unfold leafJ leafR; split <;> simp
    have en : rightL b z (lnV K b) = lnV K b + 3 := by simp [rightL, hl0.1]
    simp only [rightT, hl] at hC
    have rB := IB hC.left en
    have cP := hC.right
    rw [tm_len] at cP
    have hP := (pairX hA (rB.ok.wid wb) sc (.inl (by decide))).wid (show 1 + 1 = 2 from rfl)
    rw [en, rightS_none hl0.2, rightF_none hl0.2]
    refine ⟨?_, fun fk hk => ?_⟩
    · rw [← Nat.add_assoc]
      exact evr_push X.hI (by omega) hP (At.cast cP (by omega))
    · rw [← ovS (Y0.cx fk hk) a] at hA
      exact pairCap hA (rA.fail fk hk) (rB.fail fk hk) sc
  | some lf =>
    simp only [rightT, hl] at hC
    unfold leafJ at hl
    split at hl
    · rename_i u
      obtain rfl := Option.some.inj hl
      exact leaf (liT 6 u).length (fun _ => u) rfl rfl (load_const hC.left) (fun _ _ _ => rfl) hC.right
    · rename_i s
      obtain rfl := Option.some.inj hl
      simp only [OkV] at ob
      exact leaf 1 (fun env => env s) rfl rfl (load_loc (by omega) X.nl251 hC.left)
        (fun env env' q => q s (by simp [rd])) hC.right
    · simp at hl

/-- **the head of a LET, all outcomes**: `free`'s call of the shared routine, or the value and its way into the slots -/
theorem letO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) (s w : Nat) (v : Nd) (h : Nat) (ov : OkV K v) (wv : wd K v = w)
    (hk0 : s + w ≤ K.nl) (hC : At C h (letC K.p s h (frV w v) (tm K v h ++ popN K.p s w)))
    (rv : frV w v = none → At C h (tm K v h) → EVO KL C h (lnV K v) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rd v) (wr K.p v) (wd K v) (sv K v) (svF K fsX v)) :
    LetHd KL C h (letL (frV w v) (lnV K v + popL w)) K.p K.nl (IGp IG E0 K.p) K.hb E0 (rd v) (wr K.p v) s w (letV K.hb (frV w v) (sv K v)) ∧
    ∀ fk, fk ≠ .stuck → CapW fk (stubW fk) KL C h K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rd v) (letVF K.hb (frV w v) (svF K fsX v)) := by
  cases hf : frV w v with
  | none =>
    rw [hf] at hC
    have r := rv hf hC.left
    have cs := hC.right; rw [tm_len] at cs
    exact ⟨letHd_val X.hI (r.ok.wid wv) cs hk0 X.nl251, r.fail⟩
  | some j =>
    obtain ⟨rfl, rfl⟩ := frV_some hf
    rw [hf] at hC
    simp only [OkV, OkL] at ov
    have jn : j < K.nl := by omega
    have st : ∀ env env' sp H, (∀ k, rd (.prim 10 [.loc j 1]) k → env k = env' k) → freeS K.hb j env sp H = freeS K.hb j env' sp H := fun env env' sp H q => by
      simp only [freeS]; rw [q j (by simp [rd, rdL])]
    have c1 : C[h + 1]? = some (.jal 1 ((11 : Nat) - ((h + 1 : Nat) : Int))) := hC 1 (by simp [letC])
    refine ⟨⟨fun s1 env H u H1 I0 z0 F0 O0 R0 L0 A0 hS => ?_, st⟩, fun fk hk => noCap (fun env sp H q => ?_) fun env env' sp H q => ?_⟩
    · obtain ⟨s2, r, I2, z2, x31, x8, -, F2, R2, A2, m⟩ := freeMid (nl := K.nl) (k0 := s) X.hI (hC 0 (by simp [letC])) c1 (hC 2 (by simp [letC])) X.al.give
        (by have := X.al.lt; omega) X.c18 (fun s hs => X.cb s hs.1 _ _ c1) jn (by omega) X.nl251 I0 z0 F0 O0 R0 L0 A0 hS
      refine ⟨s2, env, r, I2, z2, by rw [x31], x8, F2, ?_, R2, L0.post' x8 r.star.b (by rw [x31]), A2, fun _ _ => rfl, fun a ha hW => m a ha (hW s (by omega) (.inr ⟨by omega, by omega⟩))⟩
      rw [FrameOK, x31, x8]; exact O0
    · simp only [letVF] at q; cases e : freeS K.hb j env sp H <;> rw [e] at q <;> simp [ofO] at q; exact hk q.symm
    · simp only [letVF]; rw [st env env' sp H q]

mutual
theorem runVO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) :
    ∀ (e : Nd) (h : Nat), OkV K e → OpV e → At C h (tm K e h) → h + lnV K e < C.length →
    EVO KL C h (lnV K e) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rd e) (wr K.p e) (wd K e) (sv K e) (svF K fsX e)
  | .const v, h, _, _, hC, hl => by
    simp only [tm, lnV, rd, wr, wd, sv, svF] at hC hl ⊢
    refine ⟨constX X.hI hC, fun fk hk => ?_⟩
    have Y := Y0.cx fk hk
    have h6 := Y.h6
    cases fk with
    | cap => exact noCap (leafF_ne (by decide) _) (fun _ _ _ _ _ => rfl)
    | stuck => exact absurd rfl Y.hk
    | room => rw [Y.t1 rfl]; exact constRoom X.hI (fun _ q => q.1) hC (by omega) X.c18 (by omega)
  | .loc s w, h, hok, _, hC, hl => by
    simp only [tm, lnV, rd, wr, wd, sv, svF, OkV] at hok hC hl ⊢
    refine ⟨localX X.hI X.p20 X.nl251 w s h hok hC, fun fk hk => ?_⟩
    have Y := Y0.cx fk hk
    have h6 := Y.h6
    cases fk with
    | cap => exact noCap (localF_ne (by decide) w s) (fun env env' sp H hk => localF_stable w s env env' sp H hk)
    | stuck => exact absurd rfl Y.hk
    | room => rw [Y.t1 rfl]; exact localRoom X.hI (fun _ q => q.1) X.p20 X.nl251 (by omega) X.c18 w s h hok hC (by omega)
  | .bin op a b, h, hok, hop, hC, hl => by
    simp only [tm, lnV, rd, wr, wd, sv, svF, OkV, OpV] at hok hop hC hl ⊢
    obtain ⟨oa, ob, wa, wb, sc⟩ := hok
    obtain ⟨op1, pa, pb⟩ := hop
    obtain ⟨ca, cb, cu⟩ := At.mid hC
    rw [tm_len] at cb cu
    have rA := runVO X Y0 a h oa pa ca (by omega)
    obtain ⟨hP, cP⟩ := operO Y0 X (.inl ⟨rfl, rfl⟩) ob wa wb sc rA cb (fun q en => runVO X Y0 b _ ob pb q (by omega))
    refine ⟨binX X.hI hP (At.cast cu (by rw [rightT_len, tm_len]; omega)) op1, fun fk hk => ?_⟩
    exact binCap (cP fk hk) hk
  | .ite c a b t e, h, hok, hop, hC, hl => by
    cases hsig : sigS c a b with
    | some q =>
      obtain ⟨s, s'⟩ := q
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
      -- IfHd: the signed IF runs as the plain IF of its head ⟨3, loc s, loc s'⟩
      obtain ⟨e1, -, e3, -, e5, -⟩ := ite_hd K 2 (.bin 1 (.loc s 1) (.const 9223372036854775808))
        (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e
      simp only [ifHdOf_some hsig] at e1 e3 e5
      have eF : svF K fsX (.ite 2 (.bin 1 (.loc s 1) (.const 9223372036854775808))
          (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e) = svF K fsX (.ite 3 (.loc s 1) (.loc s' 1) t e) := by
        simp [svF, sigS]
      have hok' : OkV K (.ite 3 (.loc s 1) (.loc s' 1) t e) := by
        simp only [OkV] at hok ⊢
        obtain ⟨⟨os, -⟩, ⟨os', -⟩, ot, oe, -, -, we, -, -, -⟩ := hok
        exact ⟨os, os', ot, oe, rfl, rfl, we, fun k _ q => by simp [wr] at q, fun k _ q => by simp [wr] at q,
          fun k _ q => by simp [wr] at q⟩
      have hop' : OpV (.ite 3 (.loc s 1) (.loc s' 1) t e) := by
        simp only [OpV] at hop ⊢; exact ⟨trivial, trivial, hop.2.2.1, hop.2.2.2⟩
      have r := runVO X Y0 (.ite 3 (.loc s 1) (.loc s' 1) t e) h hok' hop' (by rw [← e5]; exact hC) (by rw [← e3]; exact hl)
      rw [e1, e3, eF]
      exact ⟨r.ok.mono (fun k q => by simpa [rd] using q) (fun k q => by simpa [wr] using q),
        fun fk hk => (r.fail fk hk).mono (fun k q => by simpa [rd] using q)⟩
    | none =>
    simp only [tm, lnV, sigLen, rd, wr, wd, sv, svF, OkV, OpV, hsig] at hok hop hC hl ⊢
    obtain ⟨oa, ob, ot, oe, wa, wb, we, sb, st', se⟩ := hok
    obtain ⟨pa, pb, pt, pe⟩ := hop
    have cA := hC.left.left.left.left.left
    have cB := hC.left.left.left.left.right
    have cH := hC.left.left.left.right
    have cT := hC.left.left.right
    have cJ := At.one hC.left.right
    have cE := hC.right
    simp only [List.length_append, tm_len, rightT_len, brHd, List.length_cons, List.length_nil] at cB cH cT cJ cE
    have rA := runVO X Y0 a h oa pa cA (by omega)
    obtain ⟨hP, cP⟩ := operO Y0 X (.inr ⟨rfl, rfl⟩) ob wa wb sb rA cB (fun q en => runVO X Y0 b _ ob pb q (by omega))
    have rT := runVO X Y0 t _ ot pt (At.cast cT (show _ = h + lnV K a + rightL b 16 (lnV K b) + 2 by omega)) (by omega)
    have rE := runVO X Y0 e _ oe pe (At.cast cE (show _ = h + lnV K a + rightL b 16 (lnV K b) + 3 + lnV K t by omega)) (by omega)
    have e5 : h + lnV K a + rightL b 16 (lnV K b) + 2 = h + (lnV K a + rightL b 16 (lnV K b)) + 2 := by omega
    have e6 : h + lnV K a + rightL b 16 (lnV K b) + 3 + lnV K t = h + (lnV K a + rightL b 16 (lnV K b)) + 3 + lnV K t := by omega
    refine ⟨?_, fun fk hk => ?_⟩
    · have hT := rT.ok
      have hE := rE.ok.wid we
      rw [e5] at hT; rw [e6] at hE
      exact ifX hP (At.cast cH (by omega)) hT (by rw [← cJ]; congr 1; omega) hE st' se (by omega) X.c18
    · have Y := Y0.cx fk hk
      rw [← ovS Y a, ← ovS Y b, ← oW_right, ← oW_pair] at hP
      exact ifCap hP (cP fk hk) (At.cast cH (by omega))
        ((rT.fail fk hk).pcEq e5) ((rE.fail fk hk).pcEq e6) st' se (by omega) X.c18
  | .letE s w v b, h, hok, hop, hC, hl => by
    simp only [tm, lnV, rd, wr, wd, sv, svF, OkV, OpV] at hok hop hC hl ⊢
    obtain ⟨ov, ob, wv, hk0, sc⟩ := hok
    have cb := hC.right; rw [letC_len, List.length_append, tm_len, popN_len] at cb
    obtain ⟨hd, hc⟩ := letO X Y0 s w v h ov wv hk0 hC.left fun q cv => runVO X Y0 v h ov (hop.1 q) cv (by rw [q] at hl; simp only [letL] at hl; omega)
    have rb := runVO X Y0 b _ ob hop.2 cb (by omega)
    refine ⟨letX hd rb.ok sc, fun fk hk => ?_⟩
    rw [← ovS (Y0.cx fk hk) v, ← oW_letV] at hd
    exact letCap hd (hc fk hk) (rb.fail fk hk) sc
  | .pair cs, h, hok, hop, hC, hl => by
    simp only [tm, tmL_def, lnV, lnL_def, rd, wr, wd, sv, svF, OkV, OpV] at hok hop hC hl ⊢; exact runLO X Y0 cs h hok hop hC hl
  | .call id as, h, hok, hop, hC, hl => by
    simp only [tm, tmL_def, lnV, lnL_def, rd, wr, wd, sv, svF, OkV, OpV] at hok hop hC hl ⊢
    obtain ⟨oa, hid, wa⟩ := hok
    have rA := runLO X Y0 as h oa hop hC.left (by omega)
    have hA := rA.ok.wid wa
    have hj := At.one hC.right
    rw [tmL_len] at hj
    have hcb : ∀ s, IG s → s.b + s.lo (h + lnL K as + 1) < 2 ^ 64 := fun s hs => X.cb s hs _ _ hj
    refine ⟨callXS X.ig hA hj (by omega) (X.defs id hid) X.e62 hcb (X.tl id hid) X.c18, fun fk hk => ?_⟩
    have Y := Y0.cx fk hk
    rw [← olS Y as] at hA
    exact callCap X.ig hA (rA.fail fk hk) hj (by omega) (Y.defs id hid) X.e62 hcb (X.tl id hid) X.c18
  | .prim pn as, h, hok, hop, hC, hl => by
    simp only [tm, tmL_def, lnV, lnL_def, rd, wr, wd, sv, svF, OkV, OpV] at hok hop hC hl ⊢
    obtain ⟨oa, wa, h0⟩ := hok
    have pl := primT_len K pn 0
    have rA := runLO X Y0 as h oa hop.2 hC.left (by unfold primLen at hl pl; split at hl <;> omega)
    have hU := hC.right; rw [tmL_len] at hU
    exact primO X Y0 pn as h hop.1 oa wa h0 rA hU hl
  | .loop z s, h, hok, hop, hC, hl => by
    simp only [tm, lnV, rd, wr, wd, sv, svF, OkV, OpV] at hok hop hC hl ⊢
    obtain ⟨oz, os, hp, hpn, hWp, hsc⟩ := hok
    have cH := hC.left.left.left
    have cZ := hC.left.left.right
    have cD := hC.left.right
    have cS := hC.right
    simp only [List.length_append, tmT_len, loopHead, loopDec, List.length_cons, List.length_nil] at cZ cD cS
    have rZ := runTO X Y0 z _ _ _ _ oz hop.1 (At.cast cZ (show _ = h + 3 by omega)) (by omega) (by omega) (by omega)
    have rS := runTO X Y0 s _ _ _ _ os hop.2 (At.cast cS (show _ = h + 3 + lnT K z + 2 by omega)) (by omega) (by omega)
      (by omega)
    refine ⟨(loopXS X.hI cH (At.cast cD (by omega)) rZ.ok rS.ok hp hpn hWp hsc X.nl251 (by omega) (by omega) X.c18).mono
      (fun _ q => q) (fun k q => by rcases q with q | q | q <;> simp_all), fun fk hk => ?_⟩
    have Y := Y0.cx fk hk
    have hS := rS.ok
    rw [← otS Y s] at hS
    exact loopWCap X.hI cH (At.cast cD (by omega)) hS (rZ.fail fk hk) (rS.fail fk hk) Y.hk hp hpn hWp hsc X.nl251
      (by omega) (by omega) X.c18
  | .cont _, _, hok, _, _, _ => by simp only [OkV] at hok
termination_by e => 2 * sizeOf e
theorem runTO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) :
    ∀ (e : Nd) (h Xt Hd w : Nat), OkT K e w → OpV e →
    At C h (tmT K e h Xt Hd) → h + lnT K e ≤ C.length → Xt < C.length → Hd < C.length →
    EVOt KL C h K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rd e) (wr K.p e) w Xt Hd (st K e) (stF K fsX e)
  | .ite c a b t e, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    cases hsig : sigS c a b with
    | some q =>
      obtain ⟨s, s'⟩ := q
      obtain ⟨rfl, rfl, rfl⟩ := sigS_eq hsig
      -- IfHd: the signed IF runs as the plain IF of its head ⟨3, loc s, loc s'⟩
      obtain ⟨-, e2, -, e4, -, e6⟩ := ite_hd K 2 (.bin 1 (.loc s 1) (.const 9223372036854775808))
        (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e
      simp only [ifHdOf_some hsig] at e2 e4 e6
      have eF : stF K fsX (.ite 2 (.bin 1 (.loc s 1) (.const 9223372036854775808))
          (.bin 1 (.loc s' 1) (.const 9223372036854775808)) t e) = stF K fsX (.ite 3 (.loc s 1) (.loc s' 1) t e) := by
        simp [stF, svF, sigS]
      have hok' : OkT K (.ite 3 (.loc s 1) (.loc s' 1) t e) w := by
        simp only [OkT, OkV] at hok ⊢
        obtain ⟨⟨os, -⟩, ⟨os', -⟩, ot, oe, -, -, -, -, -⟩ := hok
        exact ⟨os, os', ot, oe, rfl, rfl, fun k _ q => by simp [wr] at q, fun k _ q => by simp [wr] at q,
          fun k _ q => by simp [wr] at q⟩
      have hop' : OpV (.ite 3 (.loc s 1) (.loc s' 1) t e) := by
        simp only [OpV] at hop ⊢; exact ⟨trivial, trivial, hop.2.2.1, hop.2.2.2⟩
      have r := runTO X Y0 (.ite 3 (.loc s 1) (.loc s' 1) t e) h Xt Hd w hok' hop' (by rw [← e6]; exact hC)
        (by rw [← e4]; exact hl) hX hH
      rw [e2, eF]
      exact ⟨r.ok.mono (fun k q => by simpa [rd] using q) (fun k q => by simpa [wr] using q),
        fun fk hk => (r.fail fk hk).mono (fun k q => by simpa [rd] using q)⟩
    | none =>
    simp only [tmT, rd, wr, st, stF, OkT, OpV, hsig] at hok hop hC ⊢
    simp only [lnT, sigLen, hsig] at hl
    obtain ⟨oa, ob, ot, oe, wa, wb, sb, st', se⟩ := hok
    obtain ⟨pa, pb, pt, pe⟩ := hop
    have cA := hC.left.left.left.left.left
    have cB := hC.left.left.left.left.right
    have cH := hC.left.left.left.right
    have cT := hC.left.left.right
    have cE := hC.right
    simp only [List.length_append, tm_len, tmT_len, rightT_len, brHd, List.length_cons, List.length_nil] at cB cH cT cE
    have l1 := lnT_pos K e
    have rA := runVO X Y0 a h oa pa cA (by omega)
    obtain ⟨hP, cP⟩ := operO Y0 X (.inr ⟨rfl, rfl⟩) ob wa wb sb rA cB (fun q en => runVO X Y0 b _ ob pb q (by omega))
    have rT := runTO X Y0 t _ Xt Hd w ot pt (At.cast cT (show _ = h + lnV K a + rightL b 16 (lnV K b) + 2 by omega)) (by omega) hX hH
    have rE := runTO X Y0 e _ Xt Hd w oe pe (At.cast cE (show _ = h + lnV K a + rightL b 16 (lnV K b) + 3 + lnT K t by omega))
      (by omega) hX hH
    have e5 : h + lnV K a + rightL b 16 (lnV K b) + 2 = h + (lnV K a + rightL b 16 (lnV K b)) + 2 := by omega
    have e6 : h + lnV K a + rightL b 16 (lnV K b) + 3 + lnT K t = h + (lnV K a + rightL b 16 (lnV K b)) + 3 + lnT K t := by omega
    refine ⟨?_, fun fk hk => ?_⟩
    · have hT := rT.ok
      have hE := rE.ok
      rw [e5] at hT; rw [e6] at hE
      exact ifT hP (At.cast cH (by omega)) hT hE st' se (by omega) X.c18
    · have Y := Y0.cx fk hk
      rw [← ovS Y a, ← ovS Y b, ← oW_right, ← oW_pair] at hP
      exact ifTCap hP (cP fk hk) (At.cast cH (by omega))
        ((rT.fail fk hk).pcEq e5) ((rE.fail fk hk).pcEq e6) st' se (by omega) X.c18
  | .letE s w' v b, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, rd, wr, st, stF, OkT, OpV] at hok hop hC ⊢
    simp only [lnT] at hl
    obtain ⟨ov, ob, wv, hk0, sc⟩ := hok
    have cb := hC.right; rw [letC_len, List.length_append, tm_len, popN_len] at cb
    have l1 := lnT_pos K b
    obtain ⟨hd, hc⟩ := letO X Y0 s w' v h ov wv hk0 hC.left fun q cv => runVO X Y0 v h ov (hop.1 q) cv (by rw [q] at hl; simp only [letL] at hl; omega)
    have rb := runTO X Y0 b _ Xt Hd w ob hop.2 cb (by omega) hX hH
    refine ⟨letT hd rb.ok sc, fun fk hk => ?_⟩
    rw [← ovS (Y0.cx fk hk) v, ← oW_letV] at hd
    exact letTCap hd (hc fk hk) (rb.fail fk hk) sc
  | .cont e, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, rd, wr, st, stF, OkT, OpV] at hok hop hC ⊢
    simp only [lnT] at hl
    obtain ⟨oe, we, hp, hpn⟩ := hok
    obtain ⟨ce, cs, cj⟩ := At.mid hC
    simp only [tm_len, popN_len] at cs cj
    have re := runVO X Y0 e h oe hop ce (by omega)
    exact ⟨contT X.hI (re.ok.wid we) cs (At.one cj) hp hpn X.nl251 hH (by omega) X.c18,
      fun fk hk => contCap (re.fail fk hk)⟩
  | .const v, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, rd, wr, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
  | .loc s' w', h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, rd, wr, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
  | .bin op a b, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
  | .pair cs, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
  | .call id as, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
  | .prim pn as, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
  | .loop z s, h, Xt, Hd, w, hok, hop, hC, hl, hX, hH => by
    simp only [tmT, st, stF, OkT] at hok hC ⊢; simp only [lnT] at hl
    have r := runVO X Y0 _ h hok.1 hop hC.left (by omega)
    exact ⟨valT (r.ok.wid hok.2) (by have hj := At.one hC.right; rwa [tm_len] at hj) hX (by omega) X.c18,
      fun fk hk => exitCap (r.fail fk hk)⟩
termination_by e => 2 * sizeOf e + 1
theorem runLO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) :
    ∀ (cs : List Nd) (h : Nat), OkL K cs → OpL cs → At C h (tmL K cs h) → h + lnL K cs < C.length →
    EVO KL C h (lnL K cs) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rdL cs) (wrL K.p cs) (wdL K cs) (svL K cs)
      (svLF K fsX cs)
  | cs, h, hok, hop, hC, hl => by
    obtain ⟨-, -, -, -, -, ok2, op2⟩ := ld_side K cs PushW.cap hok hop
    have cR := hC.right
    rw [grpT_len] at cR
    exact grpO X Y0 hok hop hC hl (runRO X Y0 cs (ldN PushW.cap cs) _ ok2 op2 cR (by unfold lnL at hl; omega))
termination_by cs => 2 * sizeOf cs + 1
theorem runRO (X : RunCxS K C IG E0 c28 KL) (Y0 : OCx K C IG E0 fsX KL) :
    ∀ (cs : List Nd) (m h : Nat), OkL K (cs.drop m) → OpL (cs.drop m) → At C h (tmR K cs m h) → h + lnR K cs m < C.length →
    EVO KL C h (lnR K cs m) K.p K.nl (IGp IG E0 K.p) IG K.hb E0 (rdL (cs.drop m)) (wrL K.p (cs.drop m)) (wdL K (cs.drop m))
      (svL K (cs.drop m)) (svLF K fsX (cs.drop m))
  | [], m, h, _, _, _, _ => by
    simp only [lnR, List.drop_nil, rdL, wrL, wdL, svL, svLF]
    exact ⟨nilX.mono (fun _ h => h.elim) (fun _ h => h.elim),
      fun fk hk => noCap (fun _ _ _ => by simp [nilF]) (fun _ _ _ _ _ => rfl)⟩
  | _ :: cs, m + 1, h, hok, hop, hC, hl => by
    simp only [tmR, lnR, List.drop_succ_cons] at hok hop hC hl ⊢; exact runRO X Y0 cs m h hok hop hC hl
  | c :: cs, 0, h, hok, hop, hC, hl => by
    simp only [tmR, lnR, List.drop_zero, rdL, wrL, wdL, svL, svLF, OkL, OpL] at hok hop hC hl ⊢
    obtain ⟨oc, ocs, sc, -⟩ := hok
    have r1 := runVO X Y0 c h oc hop.1 hC.left (by omega)
    have r2 := runRO X Y0 cs 0 (h + lnV K c) ocs hop.2 (by have := hC.right; rwa [tm_len] at this) (by omega)
    refine ⟨pairX r1.ok r2.ok sc (okL_pos cs 0 ocs), fun fk hk => ?_⟩
    have h1 := r1.ok
    rw [← ovS (Y0.cx fk hk) c] at h1
    exact pairCap h1 (r1.fail fk hk) (r2.fail fk hk) sc
termination_by cs => 2 * sizeOf cs
end

end runO


end Templates
