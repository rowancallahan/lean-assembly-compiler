/- NAT-TRIAL: towards the converse of `Cap.eval_emit`: if the emitted program has a value within the capacity (`Cap.Ev`), the reference semantics does
not stop at the capacity. PROVED HERE: the node lemma (`NoStop.node`), for every expression, given `NoStop.Hyp` about the defs it calls.
NOT PROVED YET: the induction over a loop's counter and over the list of defs, which gives `Hyp`; so nothing here says anything about a whole program.
Idea: "`Sem` stops at the capacity" implies "the term has no bounded value", said as `Any` = `∀ r, PEv P env x r`. The rules of Res.lean do the
inversions; `Cap.node_ok` (the forward direction) gives the values of the parts that did not stop. -/
import Res
import Nano.Main.SemStable
import Nano.Parser.SelfOKP
namespace ExprSpec
open NanoMain ParSpec

/-! ## `Cap.Ev` has one value -/
mutual
theorem Cap.Ev.up {P : Prog} : ∀ {env x v}, Cap.Ev P env x v → ExprSpec.Ev P env x v
  | _, _, _, .bv h => .bv h
  | _, _, _, .lt a b => .lt a.up b.up
  | _, _, _, .litU => .litU
  | _, _, _, .litN => .litN
  | _, _, _, .bin h a b => .bin h a.up b.up
  | _, _, _, .iteT c t => .iteT c.up t.up
  | _, _, _, .iteF c t => .iteF c.up t.up
  | _, _, _, .mk a b => .mk a.up b.up
  | _, _, _, .cases a b => .cases a.up b.up
  | _, _, _, .natZ a b => .natZ a.up b.up
  | _, _, _, .natS a b => .natS a.up b.up
  | _, _, _, .nil => .nil
  | _, _, _, .prim a h _ => .prim a.up h
  | _, _, _, .call a h1 h2 b => .call a.up h1 h2 b.up
theorem Cap.EvB.up {P : Prog} : ∀ {env x q}, Cap.EvB P env x q → ExprSpec.EvB P env x q
  | _, _, _, .eq a b => .eq a.up b.up
  | _, _, _, .lt a b => .lt a.up b.up
  | _, _, _, .eqN a b => .eqN a.up b.up
  | _, _, _, .ltN a b => .ltN a.up b.up
theorem Cap.EvL.up {P : Prog} : ∀ {env xs vs}, Cap.EvL P env xs vs → ExprSpec.EvL P env xs vs
  | _, _, _, .nil => .nil
  | _, _, _, .cons a b => .cons a.up b.up
end

variable {P : Prog}
theorem Cap.Ev.pev {env x v} (h : Cap.Ev P env x v) : PEv P env x v := fun hP _ h' => Ev_det hP h'.up h.up rfl
theorem Cap.EvL.pev {env xs vs} (h : Cap.EvL P env xs vs) : PEvL P env xs vs := fun hP _ h' => EvL_det hP h'.up h.up rfl

namespace NoStop
/-- no bounded value: anything may be said of it -/
def Any (P : Prog) (env : List V) (x : X) : Prop := ∀ r, PEv P env x r
def BadL (P : Prog) (env : List V) (xs : List X) : Prop := ∃ x ∈ xs, Any P env x
def AnyCall (P : Prog) (n : String) (vs : List V) : Prop := ∃ body b, P.lookup n = some body ∧ strip vs.length body = some b ∧ Any P vs.reverse b

theorem evL_mem {env x} : ∀ {xs vs}, Cap.EvL P env xs vs → x ∈ xs → ∃ v, Cap.Ev P env x v
  | _, _, .nil, h => by cases h
  | _, _, .cons a b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, a⟩
    · exact evL_mem b h
theorem Any.no {env x} (h : Any P env x) (hP : NamesOK P) {v} (h' : Cap.Ev P env x v) : False := by
  cases (h (.n 0) hP _ h').symm.trans (h (.n 1) hP _ h')
theorem BadL.no {env xs} (h : BadL P env xs) (hP : NamesOK P) {vs} (h' : Cap.EvL P env xs vs) : False := by
  obtain ⟨x, hx, ha⟩ := h; obtain ⟨v, hv⟩ := evL_mem h' hx; exact ha.no hP hv
theorem BadL.call {env xs n body} (h : BadL P env xs) (hl : P.lookup n = some body) : Any P env (apps (.c n []) xs) :=
  fun _ => .call' hl fun hP _ _ _ h' _ _ => (h.no hP h').elim
theorem BadL.prim {env xs n} (h : BadL P env xs) (hn : n ∈ primNames) : Any P env (apps (.c n []) xs) :=
  fun _ => .prim' hn fun hP _ _ h' _ _ => (h.no hP h').elim
theorem AnyCall.call {env xs n vs} (h : AnyCall P n vs) (hs : Cap.EvL P env xs vs) : Any P env (apps (.c n []) xs) := by
  obtain ⟨body, b, hl, hst, hb⟩ := h; exact fun r => .call hs.pev hl hst (hb r)

/-! ## where `Sem` can stop at the capacity -/
macro "cp" l:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [bind, Except.bind, pure, Except.pure, val] $[$l]?)

theorem cap_bin {cx op a b env} (h : ev cx (.bin op a b) env = .error .cap) : (ev cx a env = .error .cap) ∨ (ev cx b env = .error .cap) := by
  simp only [ev] at h
  rcases ha : ev cx a env with e | (xs | xs) <;> rw [ha] at h <;> (try cp at h)
  · cases h; exact .inl rfl
  · rcases hb : ev cx b env with e | (ys | ys) <;> rw [hb] at h <;> (try cp at h)
    · cases h; exact .inr rfl
    · split at h
      · rename_i x y
        rcases hz : binop op x y with e | z <;> rw [hz] at h <;> cases h
        unfold binop at hz; split at hz <;> cases hz
      · cases h
    · cases h
  · cases h
theorem cap_ite {cx c a b t e env} (h : ev cx (.ite c a b t e) env = .error .cap) : (ev cx a env = .error .cap) ∨ (ev cx b env = .error .cap) ∨
    (∃ x y, (ev cx a env = .ok (.inl [.w x])) ∧ (ev cx b env = .ok (.inl [.w y])) ∧ (ev cx (if CmpTab.sem c x y then t else e) env = .error .cap)) := by
  simp only [ev] at h
  rcases ha : ev cx a env with e' | (xs | xs) <;> rw [ha] at h <;> (try cp at h)
  · cases h; exact .inl rfl
  · rcases hb : ev cx b env with e' | (ys | ys) <;> rw [hb] at h <;> (try cp at h)
    · cases h; exact .inr (.inl rfl)
    · split at h
      · rename_i x y
        refine .inr (.inr ⟨x, y, rfl, rfl, ?_⟩)
        split at h
        · split at h <;> simp_all
        · cases h
      · cases h
    · cases h
  · cases h
theorem cap_let {cx s w v b env} (h : ev cx (.letE s w v b) env = .error .cap) : (ev cx v env = .error .cap) ∨
    (∃ x env', (ev cx v env = .ok (.inl x)) ∧ (setSlots env s x = .ok env') ∧ (ev cx b env' = .error .cap)) := by
  simp only [ev] at h
  rcases hv : ev cx v env with e | (x | x) <;> rw [hv] at h <;> (try cp at h)
  · cases h; exact .inl rfl
  · split at h
    · rcases hs : setSlots env s x with e | env' <;> rw [hs] at h <;> (try cp at h)
      · unfold setSlots at hs; split at hs <;> cases hs; cases h
      · exact .inr ⟨x, env', rfl, hs, h⟩
    · cases h
  · cases h
theorem cap_L {cx a as env} (h : evL cx (a :: as) env = .error .cap) : (ev cx a env = .error .cap) ∨ (evL cx as env = .error .cap) := by
  simp only [evL] at h
  rcases ha : ev cx a env with e | (x | x) <;> rw [ha] at h <;> (try cp at h)
  · cases h; exact .inl rfl
  · rcases hb : evL cx as env with e | ys <;> rw [hb] at h <;> (try cp at h) <;> cases h
    exact .inr rfl
  · cases h
theorem cap_pair {cx cs env} (h : ev cx (.pair cs) env = .error .cap) : evL cx cs env = .error .cap := by
  simp only [ev] at h
  rcases hb : evL cx cs env with e | ys <;> rw [hb] at h <;> (try cp at h) <;> cases h; rfl
theorem cap_cont {cx e env} (h : ev cx (.cont e) env = .error .cap) : ev cx e env = .error .cap := by
  simp only [ev] at h
  rcases hb : ev cx e env with e | (ys | ys) <;> rw [hb] at h <;> (try cp at h) <;> cases h; rfl
theorem cap_call {cx i as env} (h : ev cx (.call i as) env = .error .cap) : (evL cx as env = .error .cap) ∨
    (∃ xs f, (evL cx as env = .ok xs) ∧ (cx.defs[i]? = some f) ∧ (f xs = .error .cap)) := by
  simp only [ev] at h
  rcases hb : evL cx as env with e | xs <;> rw [hb] at h <;> (try cp at h)
  · cases h; exact .inl rfl
  · rcases hf : cx.defs[i]? with _ | f <;> rw [hf] at h <;> (try cp at h)
    · cases h
    · rcases hy : f xs with e | ys <;> rw [hy] at h <;> (try cp at h) <;> cases h
      exact .inr ⟨xs, f, rfl, rfl, hy⟩
theorem cap_prim {cx p as env} (h : ev cx (.prim p as) env = .error .cap) : (evL cx as env = .error .cap) ∨
    (∃ xs, (evL cx as env = .ok xs) ∧ (NanoMain.prim cx p xs = .error .cap)) := by
  simp only [ev] at h
  rcases hb : evL cx as env with e | xs <;> rw [hb] at h <;> (try cp at h)
  · cases h; exact .inl rfl
  · rcases hy : NanoMain.prim cx p xs with e | ys <;> rw [hy] at h <;> (try cp at h) <;> cases h
    exact .inr ⟨xs, rfl, hy⟩
/-- only `put` and `bpush` stop, on a list at the capacity -/
theorem cap_push {cx p xs} (h : NanoMain.prim cx p xs = .error .cap) : ((p = 4) ∨ (p = 9)) ∧ (∃ l v, (xs = [.b l, .w v]) ∧ (cx.κ ≤ l.length)) := by
  unfold NanoMain.prim at h
  split at h <;> try cases h
  all_goals
    unfold NanoMain.push at h; split at h
    · cases h
    · rename_i hl; exact ⟨by simp, _, _, rfl, by omega⟩

/-! ## the node lemma -/
structure Hyp (P : Prog) (cx : Ctx) (cxe : Cx) (res : Sh) (k : Nat) (Kont : List W → Except Stop (List W)) (N : Nat) : Prop where
  fw : Cap.Hyp P cx cxe res k Kont
  κ : κC ≤ cx.κ
  look : ∀ (i : Nat) (d : DefI), i < N → cxe.defs[i]? = some d → ∃ body, P.lookup (nameS d.name) = some body
  defs : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), i < N → cx.defs[i]? = some f → cxe.defs[i]? = some d → nameS d.name ≠ cxe.self.1 →
    ∀ ws vs, f ws = .error .cap → ArgsR cx.inp d.params vs ws → AnyCall P (nameS d.name) vs
  selfc : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), i < N → cx.defs[i]? = some f → cxe.defs[i]? = some d → nameS d.name = cxe.self.1 →
    ∀ ws vs, f (.w (UInt64.ofNat k) :: ws) = .error .cap → ArgsR cx.inp d.params (.n k :: vs) (.w (UInt64.ofNat k) :: ws) → AnyCall P (nameS d.name) (.n k :: vs)
  selfl : ∃ body, P.lookup cxe.self.1 = some body
  kont : ∀ st vs, Kont st = .error .cap → ArgsR cx.inp cxe.self.2 vs st → AnyCall P cxe.self.1 (.n k :: vs)

def Node (P : Prog) (cx : Ctx) (cxe : Cx) (k : Nat) (Kont : List W → Except Stop (List W)) (N : Nat) (e : Na) : Prop :=
  ∀ bs exp x sh env venv, emit cxe bs exp e = some (x, sh) → EnvR cx.inp env bs venv → FuelAt bs venv env k → callsLt N e.erase = true →
    ((ev cx e.erase env = .error .cap) → Any P venv x) ∧
    (∀ st, (ev cx e.erase env = .ok (.inr st)) → (Kont st = .error .cap) → Any P venv x)

variable {cx : Ctx} {cxe : Cx} {res : Sh} {k N : Nat} {Kont : List W → Except Stop (List W)}

theorem no_eval {e x env venv} (h1 : ev cx (Na.erase e) env ≠ .error .cap) (h2 : ∀ st, ev cx (Na.erase e) env ≠ .ok (.inr st)) :
    ((ev cx e.erase env = .error .cap) → Any P venv x) ∧ (∀ st, (ev cx e.erase env = .ok (.inr st)) → (Kont st = .error .cap) → Any P venv x) :=
  ⟨fun h => absurd h h1, fun st h _ => absurd h (h2 st)⟩

theorem bin_any {op : Nat} {xa xb : X} {venv : List V} (ho : OpTab.OpOk op) (h : Any P venv xa ∨ Any P venv xb) : Any P venv (binX op xa xb) := by
  have key (n i j : String) (hn : n ∈ binNames) : Any P venv (apps (.c n [0, 0, 0]) [U, U, U, apps (.c i [0]) [U, .c j []], xa, xb]) := fun r =>
    .bin' hn fun hP _ _ _ h1 h2 _ => by
      rcases h with h | h
      · exact (h.no hP h1).elim
      · exact (h.no hP h2).elim
  op_cases ho <;> exact key _ _ _ (by decide)

theorem bin_node {op a b} (ha : Node P cx cxe k Kont N a) (hb : Node P cx cxe k Kont N b) : Node P cx cxe k Kont N (.bin op a b) := by
  intro bs exp x sh env venv he hr hfu hc
  unfold emit at he
  rcases hea : emit cxe bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [hea] at he <;> simp only [bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
  · cases he
  split at he
  · rename_i ho; simp at he; obtain ⟨rfl, rfl⟩ := he
    simp only [Na.erase, callsLt, Bool.and_eq_true] at hc
    refine ⟨fun h => bin_any ho.2.2 ?_, fun st h _ => ?_⟩
    · rcases cap_bin (by simpa [Na.erase] using h) with h | h
      · exact .inl ((ha _ _ _ _ _ _ hea hr hfu hc.1).1 h)
      · exact .inr ((hb _ _ _ _ _ _ heb hr hfu hc.2).1 h)
    · obtain ⟨_, _, _, _, _, _, h⟩ := ev_bin (by simpa [Na.erase] using h); cases h
  · cases he

theorem ite_any {T c d t e : X} {ls} {venv : List V} (h : ∀ q, PEvB P venv c q) : Any P venv (apps (.c "ite" ls) [T, c, d, t, e]) := fun _ =>
  .ite' (fun hP h' => by cases h false hP _ h') fun hP h' => by cases h true hP _ h'

/-- the test of an emitted `if`, from what is known of its operands -/
theorem iteX_bad {r n cmp} {xa xb xt xe : X} {venv : List V} (h : Any P venv xa ∨ Any P venv xb) : Any P venv (iteX r n cmp xa xb xt xe) := by
  unfold iteX; dsimp only
  split
  · refine ite_any fun q => .eq' (fun hP _ _ h1 h2 => ?_) fun hP _ _ h1 h2 => ?_ <;>
      (rcases h with h | h; exact (h.no hP h1).elim; exact (h.no hP h2).elim)
  · refine ite_any fun q => .lt' (fun hP _ _ h1 h2 => ?_) fun hP _ _ h1 h2 => ?_ <;>
      (rcases h with h | h; exact (h.no hP h1).elim; exact (h.no hP h2).elim)

theorem iteX_arm {r n cmp x y} {xa xb xt xe : X} {venv : List V} (hx : Cap.Ev P venv xa (Cap.nv n x)) (hy : Cap.Ev P venv xb (Cap.nv n y))
    (hc : CmpTab.CmpOk cmp) (h : Any P venv (if CmpTab.sem cmp x y then xt else xe)) : Any P venv (iteX r n cmp xa xb xt xe) := by
  have arm {T c d : X} {q : Bool} {ls} (hq : PEvB P venv c q) (h : Any P venv (if q then xt else xe)) : Any P venv (apps (.c "ite" ls) [T, c, d, xt, xe]) := fun r => by
    cases q
    · exact .iteF hq (h r)
    · exact .iteT hq (h r)
  have h21 : ((2 : Nat) = 1) = False := by decide
  rcases hc with rfl | rfl <;> cases n <;> simp only [Cap.nv, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [iteX, Bool.false_eq_true, h21, ↓reduceIte]
  · refine arm (.eq hx.pev hy.pev) ?_
    rwa [show (x == y) = CmpTab.sem 1 x y by by_cases h' : x = y <;> simp [CmpTab.sem, h']]
  · refine arm (.eqN hx.pev hy.pev) ?_
    rwa [show (x.toNat == y.toNat) = CmpTab.sem 1 x y by by_cases h' : x = y <;> simp [CmpTab.sem, h', UInt64.toNat_inj]]
  · refine arm (.lt hx.pev hy.pev) ?_
    rwa [show decide (x < y) = CmpTab.sem 2 x y by simp [CmpTab.sem]]
  · refine arm (.ltN hx.pev hy.pev) ?_
    rwa [show decide (x.toNat < y.toNat) = CmpTab.sem 2 x y by simp [CmpTab.sem, UInt64.lt_iff_toNat_lt]]

theorem ite_node {c a b t e} (H : Hyp P cx cxe res k Kont N) (ha : Node P cx cxe k Kont N a) (hb : Node P cx cxe k Kont N b)
    (ht : Node P cx cxe k Kont N t) (hel : Node P cx cxe k Kont N e) : Node P cx cxe k Kont N (.ite c a b t e) := by
  intro bs exp x sh env venv he hr hfu hc
  unfold emit at he
  simp only at he
  generalize (natE cxe.nat bs a && natE cxe.nat bs b) = n at he
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at he
  rcases hea : emit cxe bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [hea] at he <;> simp only [bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
  · cases he
  rcases het : emit cxe bs exp t with _ | ⟨xt, st⟩ <;> rw [het] at he <;> simp only at he
  · cases he
  rcases hee : emit cxe bs exp e with _ | ⟨xe, se⟩ <;> rw [hee] at he <;> simp only at he
  · cases he
  rcases hr0 : exp <|> st <|> se with _ | r0 <;> rw [hr0] at he <;> simp only at he
  · cases he
  split at he
  · rename_i hk; simp at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl, hcmp, -, -⟩ := hk
    simp only [Na.erase, callsLt, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ca, cb⟩, ct⟩, ce⟩ := hc
    have opnd : ∀ (xo : X) (q : Na), emit cxe bs (some o) q = some (xo, some o) → ∀ x, ev cx q.erase env = .ok (.inl [.w x]) →
        Cap.Ev P venv xo (Cap.nv n x) := by
      intro xo q heo x hx
      obtain ⟨vo, _, hs, hvo, hRo⟩ := (Cap.node_ok H.fw q bs _ _ _ env venv heo hr hfu).1 _ hx
      cases hs
      cases n
      · simp at ho; subst ho; cases hRo; simpa [Cap.nv] using hvo
      · simp at ho; subst ho; cases hRo with
        | nt hk => subst hk; simpa [Cap.nv] using hvo
    have arm {q : Except Stop (List W ⊕ List W)} {x y} (hq : ev cx (if CmpTab.sem c x y then t.erase else e.erase) env = q)
        (h1 : q = .error .cap ∨ ∃ st, q = .ok (.inr st) ∧ Kont st = .error .cap) : Any P venv (if CmpTab.sem c x y then xt else xe) := by
      cases hs : CmpTab.sem c x y <;> rw [hs] at hq
      · have hn := hel _ _ _ _ _ _ hee hr hfu ce
        rcases h1 with rfl | ⟨st, rfl, h2⟩
        · exact hn.1 (by simpa using hq)
        · exact hn.2 st (by simpa using hq) h2
      · have hn := ht _ _ _ _ _ _ het hr hfu ct
        rcases h1 with rfl | ⟨st, rfl, h2⟩
        · exact hn.1 (by simpa using hq)
        · exact hn.2 st (by simpa using hq) h2
    refine ⟨fun h => ?_, fun st h hK => ?_⟩
    · rcases cap_ite (by simpa [Na.erase] using h) with h | h | ⟨x, y, h1, h2, h3⟩
      · exact iteX_bad (.inl ((ha _ _ _ _ _ _ hea hr hfu ca).1 h))
      · exact iteX_bad (.inr ((hb _ _ _ _ _ _ heb hr hfu cb).1 h))
      · exact iteX_arm (opnd _ a hea x h1) (opnd _ b heb y h2) hcmp (arm h3 (.inl rfl))
    · obtain ⟨x, y, h1, h2, -, h3⟩ := ev_ite (by simpa [Na.erase] using h)
      exact iteX_arm (opnd _ a hea x h1) (opnd _ b heb y h2) hcmp (arm h3 (.inr ⟨st, rfl, hK⟩))
  · cases he

theorem lt_bad {nd t v b} {venv : List V} (h : Any P venv v) : Any P venv (.lt nd t v b) :=
  fun _ => (NoEv.lt (nd := nd) (t := t) (b := b) fun hP _ h' => h.no hP h').any

theorem cases_bad {ls A B M v T1 T2 body} {venv : List V} (hv : Any P venv v) :
    Any P venv (apps (.c "Prod.casesOn" ls) [A, B, M, v, .lam T1 (.lam T2 body)]) := by
  intro r hP r' h2; generalize e : apps (.c "Prod.casesOn" ls) [A, B, M, v, .lam T1 (.lam T2 body)] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  rename_i hv' hb'
  obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
  obtain ⟨-, -, -, rfl, -, -, rfl⟩ := e2
  exact (hv.no hP hv').elim

theorem mk_bad {ls A B a b} {venv : List V} (h : Any P venv a ∨ Any P venv b) : Any P venv (apps (.c "Prod.mk" ls) [A, B, a, b]) := by
  intro r hP r' h2; generalize e : apps (.c "Prod.mk" ls) [A, B, a, b] = y at h2
  cases h2 <;> (try spk) <;> (try pc)
  rename_i ha' hb'
  obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
  obtain ⟨-, -, rfl, rfl⟩ := e2
  rcases h with h | h
  · exact (h.no hP ha').elim
  · exact (h.no hP hb').elim

theorem let_node {pr s w v b} (H : Hyp P cx cxe res k Kont N) (hv : Node P cx cxe k Kont N v) (hb : Node P cx cxe k Kont N b) :
    Node P cx cxe k Kont N (.letE pr s w v b) := by
  intro bs exp x sh env venv he hr hfu hc
  simp only [Na.erase, callsLt, Bool.and_eq_true] at hc
  unfold emit at he
  simp only at he
  generalize (!pr && cxe.nat s && natE cxe.nat bs v) = n at he
  split at he
  · cases he
  rcases hev : emit cxe bs (if n = true then some .nt else none) v with _ | ⟨xv, sv⟩ <;> rw [hev] at he <;>
    simp only [bind, Option.bind] at he
  · cases he
  rcases sv with _ | vsh <;> simp only at he
  · cases he
  split at he
  · cases he
  rename_i hck; obtain ⟨hw, hfr, -⟩ := Decidable.not_not.mp hck
  have hbad := (hv _ _ _ _ _ _ hev hr hfu hc.1).1
  have val : ∀ xs, ev cx v.erase env = .ok (.inl xs) → ∃ a, (Cap.Ev P venv xv a) ∧ (R vsh a xs) := by
    intro xs h1
    obtain ⟨a, _, hs, ha, hRa⟩ := (Cap.node_ok H.fw v bs _ _ _ env venv hev hr hfu).1 _ h1
    cases hs; exact ⟨a, ha, hRa⟩
  -- it is enough to treat a stop of the value and a stop of the body
  suffices hbody : ∀ xs env', (ev cx v.erase env = .ok (.inl xs)) → (setSlots env s xs = .ok env') →
      ((ev cx b.erase env' = .error .cap) ∨ (∃ st, (ev cx b.erase env' = .ok (.inr st)) ∧ (Kont st = .error .cap))) → Any P venv x by
    refine ⟨fun h => ?_, fun st h hK => ?_⟩
    · rcases cap_let (by simpa [Na.erase] using h) with h | ⟨xs, env', h1, h2, h3⟩
      · have hA := hbad h
        cases pr with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at he
          rcases heb : emit cxe ((s, .sh vsh) :: bs) exp b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
          · cases he
          simp at he; obtain ⟨rfl, rfl⟩ := he
          exact lt_bad hA
        | true =>
          simp only [ite_true] at he
          rcases vsh with _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at he
          all_goals try cases he
          rcases heb : emit cxe ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b with _ | ⟨xb, sb⟩ <;>
            rw [heb] at he <;> simp only at he
          · cases he
          rcases hR0 : exp <|> sb with _ | R0 <;> rw [hR0] at he <;> simp only at he
          · cases he
          split at he
          · simp at he; obtain ⟨rfl, rfl⟩ := he
            exact cases_bad hA
          · cases he
      · exact hbody xs env' h1 h2 (.inl h3)
    · obtain ⟨xs, env', h1, -, h3, h4⟩ := ev_let (by simpa [Na.erase] using h)
      exact hbody xs env' h1 h3 (.inr ⟨st, h4, hK⟩)
  intro xs env' h1 hs hq
  obtain ⟨a, ha, hRa⟩ := val xs h1
  clear h1
  have use {bs' xb sb venv'} (heb : emit cxe bs' exp b = some (xb, sb)) (hr' : EnvR cx.inp env' bs' venv') (hf' : FuelAt bs' venv' env' k) : Any P venv' xb := by
    have hn := hb _ _ _ _ _ _ heb hr' hf' hc.2
    rcases hq with h | ⟨st, h, hK⟩
    · exact hn.1 h
    · exact hn.2 st h hK
  cases pr with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at he
    rcases heb : emit cxe ((s, .sh vsh) :: bs) exp b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
    · cases he
    simp at he; obtain ⟨rfl, rfl⟩ := he
    have henv : EnvR cx.inp env' ((s, .sh vsh) :: bs) (a :: venv) := by
      refine .sh ?_ (hr.frame hs hfr)
      rw [← hRa.len]; rw [setSlots_at hs]; exact hRa
    exact fun r => .lt ha.pev (use heb henv (hfu.frame hs hfr).push r)
  | true =>
    simp only [ite_true] at he
    rcases vsh with _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at he
    all_goals try cases he
    rcases heb : emit cxe ((s + l.width, .sh r) :: (s, .sh l) :: bs) exp b with _ | ⟨xb, sb⟩ <;>
      rw [heb] at he <;> simp only at he
    · cases he
    rcases hR0 : exp <|> sb with _ | R0 <;> rw [hR0] at he <;> simp only at he
    · cases he
    split at he
    · simp at he; obtain ⟨rfl, rfl⟩ := he
      cases hRa with
      | p h1 h2 =>
        rename_i a1 a2 xs1 ys1
        obtain ⟨hx1, hy1⟩ := Cap.take_split (setSlots_at hs)
        have henv : EnvR cx.inp env' ((s + l.width, .sh r) :: (s, .sh l) :: bs) (a2 :: a1 :: venv) := by
          refine .sh ?_ (.sh ?_ (hr.frame hs hfr))
          · rw [← List.drop_drop, ← h1.len, ← h2.len, hy1]; exact h2
          · rw [← h1.len, hx1]; exact h1
        exact fun r => .cases ha.pev (use heb henv (hfu.frame hs hfr).push.push r)
    · cases he

/-! ### arguments -/
theorem args_cap (H : Hyp P cx cxe res k Kont N) : ∀ (ps : List Ps) (as : List Na), (∀ a ∈ as, Node P cx cxe k Kont N a) →
    ∀ bs xs env venv, args cxe bs ps as = some xs → EnvR cx.inp env bs venv → FuelAt bs venv env k → callsLtL N (Na.eraseL as) = true →
    evL cx (Na.eraseL as) env = .error .cap → BadL P venv xs
  | ps, [], _, bs, xs, env, venv, _, _, _, _, hw => by simp [Na.eraseL, evL] at hw
  | ps, a :: as, hall, bs, xs, env, venv, he, hr, hfu, hc, hw => by
    unfold args at he
    rcases hl : leadInp ps with ⟨n, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at he <;> simp only at he
    · cases he
    obtain ⟨ix, he⟩ : ∃ ix, (do
        let (x, sx) ← emit cxe bs (some (psSh p)) a
        if sx ≠ some (psSh p) then none else
        some (List.replicate n ix ++ x :: (← args cxe bs ps' as))) = some xs := by
      by_cases hn : n = 0
      · subst hn; exact ⟨.bv 0, by simpa using he⟩
      · rw [ite_eq_right hn] at he
        rcases hi : inpX bs with _ | ix <;> rw [hi] at he <;> simp only [bind, Option.bind] at he
        · cases he
        exact ⟨ix, he⟩
    rcases hea : emit cxe bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [hea] at he <;> simp only [bind, Option.bind] at he
    · cases he
    split at he
    · cases he
    rcases hrest : args cxe bs ps' as with _ | xs' <;> rw [hrest] at he <;> simp at he
    subst he
    simp only [Na.eraseL, callsLtL, Bool.and_eq_true] at hc
    rcases cap_L (by simpa [Na.eraseL] using hw) with h | h
    · exact ⟨x, by simp, (hall a (by simp) _ _ _ _ _ _ hea hr hfu hc.1).1 h⟩
    · obtain ⟨y, hy, hA⟩ := args_cap H ps' as (fun a' h' => hall a' (by simp [h'])) bs xs' env venv hrest hr hfu hc.2 h
      exact ⟨y, by simp [hy], hA⟩

theorem pair_node {a b} (ha : Node P cx cxe k Kont N a) (hb : Node P cx cxe k Kont N b) : Node P cx cxe k Kont N (.pair [a, b]) := by
  intro bs exp x sh env venv he hr hfu hc
  unfold emit at he
  generalize expSplit exp = pe at he
  obtain ⟨ea, eb⟩ := pe
  simp only at he
  rcases hea : emit cxe bs ea a with _ | ⟨xa, sa⟩ <;> simp only [hea, bind, Option.bind] at he
  · cases he
  rcases heb : emit cxe bs eb b with _ | ⟨xb, sb⟩ <;> simp only [heb] at he
  · cases he
  rcases sa with _ | A <;> simp only at he
  · cases he
  rcases sb with _ | B <;> simp only at he
  · cases he
  split at he
  · simp at he; obtain ⟨rfl, rfl⟩ := he
    simp only [Na.erase, Na.eraseL, callsLt, callsLtL, Bool.and_eq_true] at hc
    refine ⟨fun h => mk_bad ?_, fun st h _ => ?_⟩
    · rcases cap_L (cap_pair (by simpa [Na.erase, Na.eraseL] using h)) with h | h
      · exact .inl ((ha _ _ _ _ _ _ hea hr hfu hc.1).1 h)
      · rcases cap_L h with h | h
        · exact .inr ((hb _ _ _ _ _ _ heb hr hfu hc.2.1).1 h)
        · simp [evL] at h
    · obtain ⟨_, _, h⟩ := ev_pair (by simpa [Na.erase] using h); cases h
  · cases he

theorem nil_node (l : Bool) : Node P cx cxe k Kont N (.nil l) := by
  intro bs exp x sh env venv _ _ _ _
  refine no_eval (e := .nil l) ?_ fun st => ?_ <;> simp [Na.erase, ev, evL, NanoMain.prim, bind, Except.bind, pure, Except.pure]

/-- a push at the capacity: `PrimCap` is false -/
theorem prim_node {p as} (H : Hyp P cx cxe res k Kont N) (hall : ∀ a ∈ as, Node P cx cxe k Kont N a) : Node P cx cxe k Kont N (.prim p as) := by
  intro bs exp x sh env venv he hr hfu hc
  unfold emit at he
  split at he
  · cases he
  rename_i hp
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at he; simp only at he
  rcases hxs : args cxe bs ps as with _ | xs <;> rw [hxs] at he <;> simp only [bind, Option.bind] at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  have hn : n ∈ primNames := by
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [primInfo, Prod.mk.injEq] at hpi <;>
      (obtain ⟨rfl, -, -⟩ := hpi; decide)
  simp only [Na.erase, callsLt] at hc
  refine ⟨fun h => ?_, fun st h _ => ?_⟩
  · rcases cap_prim (by simpa [Na.erase] using h) with h | ⟨ws, h1, h2⟩
    · exact (args_cap H ps as hall bs xs env venv hxs hr hfu hc h).prim hn
    · obtain ⟨vs, hvs, hA⟩ := Cap.args_ok ps as (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu ws h1
      obtain ⟨hp', l, w, hws, hle⟩ := cap_push h2
      clear h1 h2
      have hle := Nat.le_trans H.κ hle
      refine fun r => .prim' hn fun hP vs' z hs _ hcp => ?_
      cases hvs.pev hP _ hs
      rcases hp' with rfl | rfl <;> simp only [primInfo, Prod.mk.injEq] at hpi <;> obtain ⟨rfl, rfl, rfl⟩ := hpi
      · rcases hA with _ | _ | ⟨_, h1, h⟩
        rcases h with _ | _ | ⟨_, h2, h3⟩
        cases h3; cases h2
        rcases h1 with _ | _ | ⟨ho⟩
        simp only [List.append_nil, List.singleton_append, List.cons.injEq, W.b.injEq, and_true] at hws; obtain ⟨rfl, -⟩ := hws
        exact absurd (hcp.put_lt rfl) (by rw [← ho, List.length_map]; omega)
      · rcases hA with _ | _ | ⟨_, h1, h⟩
        rcases h with _ | _ | ⟨_, h2, h3⟩
        cases h3; cases h2; cases h1
        simp only [List.append_nil, List.singleton_append, List.cons.injEq, W.b.injEq, and_true] at hws; obtain ⟨rfl, -⟩ := hws
        exact absurd (hcp.push_lt rfl) (by omega)
  · obtain ⟨_, _, _, _, h⟩ := ev_prim (by simpa [Na.erase] using h); cases h

theorem call_node {i as} (H : Hyp P cx cxe res k Kont N) (hall : ∀ a ∈ as, Node P cx cxe k Kont N a) : Node P cx cxe k Kont N (.call i as) := by
  intro bs exp x sh env venv he hr hfu hc
  simp only [Na.erase, callsLt, Bool.and_eq_true, decide_eq_true_eq] at hc
  unfold emit at he
  rcases hd : cxe.defs[i]? with _ | d <;> rw [hd] at he <;> simp only [bind, Option.bind] at he
  · cases he
  obtain ⟨body, hbody⟩ := H.look i d hc.1 hd
  have noTr : ∀ st, ev cx (Na.erase (.call i as)) env ≠ .ok (.inr st) := fun st h => by
    obtain ⟨_, _, _, _, _, _, h⟩ := ev_call (by simpa [Na.erase] using h); cases h
  refine ⟨fun h => ?_, fun st h _ => absurd h (noTr st)⟩
  have h := cap_call (by simpa [Na.erase] using h)
  by_cases hn : nameS d.name = cxe.self.1
  · rw [ite_eq_left hn] at he
    split at he
    · cases he
    cases as with
    | nil => simp [emitSelf] at he
    | cons a0 rest =>
      simp only [emitSelf] at he
      split at he
      · cases he
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at he <;> simp only [bind, Option.bind] at he
      · cases he
      obtain ⟨hvk, hk, s0, hb, hs0⟩ := hfu fi hfi
      rw [hb] at he; simp only at he
      split at he
      · cases he
      rename_i ha0
      rcases hxs : args cxe bs (d.params.drop 1) rest with _ | xs <;> rw [hxs] at he <;>
        simp only at he
      · cases he
      simp at he; obtain ⟨rfl, rfl⟩ := he
      have ha0' : a0 = .loc s0 1 := by
        cases a0 <;> simp [isFuelAt] at ha0
        obtain ⟨rfl, rfl⟩ := ha0; rfl
      subst ha0'
      have hps : d.params = .fuel :: d.params.drop 1 := by
        rcases h : d.params with _ | ⟨p, ps⟩ <;> simp_all
      simp only [Na.eraseL, callsLtL, Bool.and_eq_true] at hc
      rcases h with h | ⟨ws, f, h1, hf, h2⟩
      · rcases cap_L (by simpa [Na.eraseL] using h) with h | h
        · simp only [Na.erase, ev] at h; split at h <;> cases h
        · obtain ⟨y, hy, hA⟩ := args_cap H (d.params.drop 1) rest (fun a h => hall a (by simp [h])) bs xs env venv hxs hr hfu hc.2.2 h
          exact BadL.call ⟨y, by simp [hy], hA⟩ hbody
      · obtain ⟨x0, wr, e0, e1, rfl⟩ := evL_cons (by simpa [Na.eraseL, Na.erase] using h1)
        obtain ⟨-, e0'⟩ := ev_loc e0
        simp only [Sum.inl.injEq] at e0'
        rw [hs0] at e0'; subst e0'
        obtain ⟨vs, hvs, hA⟩ := Cap.args_ok (d.params.drop 1) rest (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu wr e1
        have hA' : ArgsR cx.inp d.params (.n k :: vs) (.w (UInt64.ofNat k) :: wr) := by
          rw [hps]; exact .sh (xs := [.w (UInt64.ofNat k)]) (by simp) (.nt (UInt64.toNat_ofNat_of_lt hk)) hA
        exact (H.selfc i f d hc.1 hf hd hn wr vs h2 hA').call (.cons (.bv hvk) hvs)
  rw [ite_eq_right hn] at he
  rcases hxs : args cxe bs d.params as with _ | xs <;> rw [hxs] at he <;> simp only at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  rcases h with h | ⟨ws, f, h1, hf, h2⟩
  · exact (args_cap H d.params as hall bs xs env venv hxs hr hfu hc.2 h).call hbody
  · obtain ⟨vs, hvs, hA⟩ := Cap.args_ok d.params as (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu ws h1
    exact (H.defs i f d hc.1 hf hd hn ws vs h2 hA).call hvs

/-- the changing state's term is among the arguments -/
theorem mem_single {bs : Bs} {x : X} : ∀ (sps : List Ps) xs, (sps.filter (· != .inp)).length = 1 →
    sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs → x ∈ xs
  | [], _, h, _ => by simp at h
  | q :: sps, xs, hl, h => by
    by_cases hq : q = .inp
    · subst hq
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false] at hl
      simp only [List.mapM_cons, beq_self_eq_true, ite_true, bind, Option.bind] at h
      rcases h2 : sps.mapM (fun q => if q == .inp then inpX bs else some x) with _ | ys <;> rw [h2] at h
      · rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp at h
      rcases h1 : inpX bs with _ | y <;> rw [h1] at h <;> simp at h
      subst h; exact List.mem_cons_of_mem _ (mem_single sps ys hl h2)
    · have hqi : (q == .inp) = false := by simpa using hq
      simp only [List.mapM_cons, hqi, Bool.false_eq_true, ite_false, bind, Option.bind] at h
      rcases h2 : sps.mapM (fun q => if q == .inp then inpX bs else some x) with _ | ys <;> rw [h2] at h <;> simp [pure] at h
      subst h; simp

theorem cont_node {e} (H : Hyp P cx cxe res k Kont N) (he0 : Node P cx cxe k Kont N e)
    (hcs : ∀ cs, e = .pair cs → ∀ a ∈ cs, Node P cx cxe k Kont N a) : Node P cx cxe k Kont N (.cont e) := by
  intro bs exp x sh env venv he hr hfu hc
  have hi : ∀ y, inpX bs = some y → Cap.Ev P venv y (.l cx.inp) := fun y hy => by
    obtain ⟨i, rfl, hv⟩ := inpX_R hr hy; exact .bv hv
  obtain ⟨body, hbody⟩ := H.selfl
  -- both cases at once: the states stop, or they have values and the rest of the loop stops
  suffices h : ((ev cx e.erase env = .error .cap) ∨ (∃ st, (ev cx e.erase env = .ok (.inl st)) ∧ (Kont st = .error .cap))) → Any P venv x by
    refine ⟨fun h1 => h (.inl (cap_cont (by simpa [Na.erase] using h1))), fun st h1 hK => ?_⟩
    obtain ⟨x0, hx0, hst⟩ := ev_cont (by simpa [Na.erase] using h1)
    have hst : st = x0 := by simpa using hst
    subst hst; exact h (.inr ⟨st, hx0, hK⟩)
  intro h
  simp only [Na.erase, callsLt] at hc
  unfold emit at he
  split at he
  · cases he
  rcases hself : cxe.self with ⟨n, sps⟩
  rw [hself] at he hbody; simp only at he hbody
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at he <;> simp only [bind, Option.bind] at he
  · cases he
  have hfv := (hfu fi hfi).1
  have fin {vs xs st} (hK : Kont st = .error .cap) (hvs : Cap.EvL P venv xs vs) (hA : ArgsR cx.inp sps vs st) :
      Any P venv (apps (.c n []) (.bv fi :: xs)) := by
    have h := H.kont st vs hK (by rw [hself]; exact hA)
    rw [hself] at h; exact h.call (.cons (.bv hfv) hvs)
  split at he
  · rename_i hlen
    rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at he <;> simp only at he
    · cases he
    rcases hee : emit cxe bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at he <;> simp only at he
    · cases he
    split at he
    · cases he
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at he <;> simp at he
    obtain ⟨rfl, -⟩ := he
    rcases h with h | ⟨st, hx0, hK⟩
    · exact BadL.call ⟨xe, List.mem_cons_of_mem _ (mem_single sps xs hlen hm), (he0 _ _ _ _ _ _ hee hr hfu hc).1 h⟩ hbody
    · obtain ⟨v, s', hs', hv, hR⟩ := (Cap.node_ok H.fw e bs _ _ _ env venv hee hr hfu).1 _ hx0
      cases hs'
      obtain ⟨vs, hvs, hA⟩ := Cap.single_args hi hv hR sps xs hlen hp hm
      exact fin hK hvs hA
  · cases e with
    | pair cs =>
      simp only at he
      rcases hxs : args cxe bs sps cs with _ | xs <;> rw [hxs] at he <;> simp at he
      obtain ⟨rfl, -⟩ := he
      simp only [Na.erase, callsLt] at hc
      rcases h with h | ⟨st, hx0, hK⟩
      · obtain ⟨y, hy, hA⟩ := args_cap H sps cs (hcs cs rfl) bs xs env venv hxs hr hfu hc (cap_pair (by simpa [Na.erase] using h))
        exact BadL.call ⟨y, List.mem_cons_of_mem _ hy, hA⟩ hbody
      · obtain ⟨ws, hws', hq⟩ := ev_pair (by simpa [Na.erase] using hx0)
        have hq : st = ws := by simpa using hq
        subst hq
        obtain ⟨vs, hvs, hA⟩ := Cap.args_ok sps cs (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu st hws'
        exact fin hK hvs hA
    | _ => simp at he

theorem none_node {e : Na} (h : ∀ bs exp, emit cxe bs exp e = none) : Node P cx cxe k Kont N e := fun bs exp _ _ _ _ he => by rw [h bs exp] at he; cases he

mutual
theorem node (H : Hyp P cx cxe res k Kont N) : ∀ e, Node P cx cxe k Kont N e
  | .const v => fun _ _ _ _ _ _ _ _ _ _ => no_eval (e := .const v) (by simp [Na.erase, ev]) (by simp [Na.erase, ev])
  | .loc s w => fun _ _ _ _ _ _ _ _ _ _ => no_eval (e := .loc s w) (by simp only [Na.erase, ev]; split <;> simp) (by simp only [Na.erase, ev]; split <;> simp)
  | .bin _ a b => bin_node (node H a) (node H b)
  | .ite _ a b t e => ite_node H (node H a) (node H b) (node H t) (node H e)
  | .letE _ _ _ v b => let_node H (node H v) (node H b)
  | .pair [] => none_node fun _ _ => by unfold emit; rfl
  | .pair [a] => none_node fun _ _ => by unfold emit; rfl
  | .pair [a, b] => pair_node (node H a) (node H b)
  | .pair (_ :: _ :: _ :: _) => none_node fun _ _ => by unfold emit; rfl
  | .call _ as => call_node H (nodeL H as)
  | .prim _ as => prim_node H (nodeL H as)
  | .nil l => nil_node l
  | .loop _ _ => none_node fun _ _ => by unfold emit; rfl
  | .cont (.pair cs) => cont_node H (node H (.pair cs)) (fun cs' h => by cases h; exact nodeL H cs)
  | .cont (.const v) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_node H (node H _) (fun _ h => by cases h)
theorem nodeL (H : Hyp P cx cxe res k Kont N) : ∀ (as : List Na), ∀ a ∈ as, Node P cx cxe k Kont N a
  | [] => fun _ h => by cases h
  | a :: as => List.forall_mem_cons.2 ⟨node H a, nodeL H as⟩
end
end NoStop
end ExprSpec
