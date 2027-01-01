/- NAT-TRIAL: the converse of `Cap.eval_emit`, **`noCap_of`** (last theorem): if the emitted program has a value on an input within the capacity
(`Cap.Ev`), the reference semantics does not stop at the capacity on it. Idea: at every node, "`Sem` stops at the capacity" implies "the term has no
bounded value", said as `Any` = `∀ r, PEv P env x r`. The rules of Res.lean do the inversions; `Cap.node_ok` (the forward direction) gives the values
of the parts that did not stop. -/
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
  | _, _, _, .binN h a b => .binN h a.up b.up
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
    first
      | (unfold NanoMain.push at h; split at h
         · cases h
         · rename_i hl; exact ⟨by simp, _, _, rfl, by omega⟩)
      | (split at h <;> cases h)

/-! ## the node lemma -/
structure Hyp (P : Prog) (cx : Ctx) (cxe : Cx) (res : Sh) (k : Nat) (Kont : List W → Except Stop (List W)) (N : Nat) : Prop where
  fw : Cap.Hyp P cx cxe res k Kont
  κ : κC ≤ cx.κ
  look : ∀ (i : Nat) (d : DefI), i < N → cxe.defs[i]? = some d → ∃ body, P.lookup (nameS d.name) = some body
  defs : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), i < N → cx.defs[i]? = some f → cxe.defs[i]? = some d → nameS d.name ≠ cxe.self.1 →
    ∀ ws vs, f ws = .error .cap → ArgsR cx.inp d.params vs ws → AnyCall P (nameS d.name) (mv d.cj vs)
  selfc : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), i < N → cx.defs[i]? = some f → cxe.defs[i]? = some d → nameS d.name = cxe.self.1 →
    ∀ ws vs, f (.w (UInt64.ofNat k) :: ws) = .error .cap → ArgsR cx.inp d.params (.n k :: vs) (.w (UInt64.ofNat k) :: ws) → AnyCall P (nameS d.name) (mv d.cj (.n k :: vs))
  selfl : ∃ body, P.lookup cxe.self.1 = some body
  kont : ∀ st vs, Kont st = .error .cap → ArgsR cx.inp cxe.self.2 vs st → AnyCall P cxe.self.1 (mv cxe.j (.n k :: vs))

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
    .bin' hn (fun hP _ _ _ h1 h2 _ => by
      rcases h with h | h
      · exact (h.no hP h1).elim
      · exact (h.no hP h2).elim) fun hP _ _ _ h1 h2 _ => by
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
theorem iteC_bad {r n cmp} {xa xb xt xe : X} {venv : List V} (h : Any P venv xa ∨ Any P venv xb) : Any P venv (iteC r n cmp xa xb xt xe) := by
  unfold iteC; dsimp only
  split
  · refine ite_any fun q => .eq' (fun hP _ _ h1 h2 => ?_) fun hP _ _ h1 h2 => ?_ <;>
      (rcases h with h | h; exact (h.no hP h1).elim; exact (h.no hP h2).elim)
  · refine ite_any fun q => .lt' (fun hP _ _ h1 h2 => ?_) fun hP _ _ h1 h2 => ?_ <;>
      (rcases h with h | h; exact (h.no hP h1).elim; exact (h.no hP h2).elim)

theorem iteX_bad {r n cmp} {xa xb xt xe : X} {venv : List V} (h : Any P venv xa ∨ Any P venv xb) : Any P venv (iteX r n cmp xa xb xt xe) := by
  unfold iteX; split
  · exact iteC_bad h.symm
  · exact iteC_bad h

theorem iteC_arm {r n cmp x y} {xa xb xt xe : X} {venv : List V} (hx : Cap.Ev P venv xa (Cap.nv n x)) (hy : Cap.Ev P venv xb (Cap.nv n y))
    (hc : cmp = 1 ∨ cmp = 2) (h : Any P venv (if CmpTab.sem cmp x y then xt else xe)) : Any P venv (iteC r n cmp xa xb xt xe) := by
  have arm {T c d : X} {q : Bool} {ls} (hq : PEvB P venv c q) (h : Any P venv (if q then xt else xe)) : Any P venv (apps (.c "ite" ls) [T, c, d, xt, xe]) := fun r => by
    cases q
    · exact .iteF hq (h r)
    · exact .iteT hq (h r)
  have h21 : ((2 : Nat) = 1) = False := by decide
  rcases hc with rfl | rfl <;> cases n <;> simp only [Cap.nv, Bool.false_eq_true, ↓reduceIte] at hx hy <;>
    simp only [iteC, Bool.false_eq_true, h21, ↓reduceIte]
  · refine arm (.eq hx.pev hy.pev) ?_
    rwa [show (x == y) = CmpTab.sem 1 x y by by_cases h' : x = y <;> simp [CmpTab.sem, h']]
  · refine arm (.eqN hx.pev hy.pev) ?_
    rwa [show (x.toNat == y.toNat) = CmpTab.sem 1 x y by by_cases h' : x = y <;> simp [CmpTab.sem, h', UInt64.toNat_inj]]
  · refine arm (.lt hx.pev hy.pev) ?_
    rwa [show decide (x < y) = CmpTab.sem 2 x y by simp [CmpTab.sem]]
  · refine arm (.ltN hx.pev hy.pev) ?_
    rwa [show decide (x.toNat < y.toNat) = CmpTab.sem 2 x y by simp [CmpTab.sem, UInt64.lt_iff_toNat_lt]]

theorem iteX_arm {r n cmp x y} {xa xb xt xe : X} {venv : List V} (hx : Cap.Ev P venv xa (Cap.nv n x)) (hy : Cap.Ev P venv xb (Cap.nv n y))
    (hc : CmpTab.CmpOk cmp) (h : Any P venv (if CmpTab.sem cmp x y then xt else xe)) : Any P venv (iteX r n cmp xa xb xt xe) := by
  unfold iteX
  rcases hc with rfl | rfl | rfl
  · exact iteC_arm hx hy (.inl rfl) h
  · exact iteC_arm hx hy (.inr rfl) h
  · exact iteC_arm hy hx (.inr rfl) (by rwa [CmpTab.sem_2, ← CmpTab.sem_4])

theorem ite_node {c a b t e} (H : Hyp P cx cxe res k Kont N) (ha : Node P cx cxe k Kont N a) (hb : Node P cx cxe k Kont N b)
    (ht : Node P cx cxe k Kont N t) (hel : Node P cx cxe k Kont N e) : Node P cx cxe k Kont N (.ite c a b t e) := by
  intro bs exp x sh env venv he hr hfu hc
  unfold emit at he
  simp only at he
  generalize (natE cxe.defs bs a && natE cxe.defs bs b) = n at he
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
  generalize (!pr && natE cxe.defs bs v) = n at he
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
          rcases vsh with _ | _ | _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at he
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
    rcases vsh with _ | _ | _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at he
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
  generalize expP cxe.defs bs exp a b = pe at he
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

/-- `rd`, `len`, `len'` of a list that the program built stop only in their arguments -/
theorem cap_blt {cx p as env} (h : ev cx (bltNd p as) env = .error .cap) : evL cx as env = .error .cap := by
  have prim67 : ∀ {q}, q = 6 ∨ q = 7 → ev cx (.prim q as) env = .error .cap → evL cx as env = .error .cap := fun hq h => by
    rcases cap_prim h with h | ⟨_, _, h⟩
    · exact h
    · have := (cap_push h).1; omega
  have one : ∀ {e}, ev cx (.pair [e]) env = .error .cap → ev cx e env = .error .cap := fun h => by
    rcases cap_L (cap_pair h) with h | h
    · exact h
    · simp [evL] at h
  unfold bltNd at h; split at h
  · rcases cap_bin h with h | h
    · exact prim67 (.inr rfl) h
    · have := one h; simp [ev] at this
  · split at h
    · exact prim67 (.inl rfl) (one h)
    · exact prim67 (.inl rfl) (one (one h))

theorem blt_node {p as} (H : Hyp P cx cxe res k Kont N) (hall : ∀ a ∈ as, Node P cx cxe k Kont N a) : Node P cx cxe k Kont N (.blt p as) := by
  intro bs exp x sh env venv he hr hfu hc
  unfold emit at he
  split at he
  · cases he
  rename_i hp
  have hp : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at he; simp only at he
  generalize (ps.map fun q => if q == Ps.inp then Ps.sh Sh.ls else q) = qs at he
  rcases hxs : args cxe bs qs as with _ | xs <;> rw [hxs] at he <;> simp only [bind, Option.bind] at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  have hn : n ∈ primNames := by
    rcases hp with rfl | rfl | rfl <;> simp only [primInfo, Prod.mk.injEq] at hpi <;> (obtain ⟨rfl, -, -⟩ := hpi; decide)
  have hc' : callsLtL N (Na.eraseL as) = true := by
    rcases hp with rfl | rfl | rfl <;> simpa [Na.erase, bltNd, callsLt, callsLtL] using hc
  refine ⟨fun h => (args_cap H qs as hall bs xs env venv hxs hr hfu hc' (cap_blt (by simpa [Na.erase] using h))).prim hn, fun st h _ => ?_⟩
  obtain ⟨_, _, ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := ev_blt hp (by simpa [Na.erase] using h) <;> cases h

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
      obtain ⟨hvk, hk, s0, hb, hs0⟩ := hfu.1 fi hfi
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
          exact BadL.call ⟨y, mv_mem.2 (by simp [hy]), hA⟩ hbody
      · obtain ⟨x0, wr, e0, e1, rfl⟩ := evL_cons (by simpa [Na.eraseL, Na.erase] using h1)
        obtain ⟨-, e0'⟩ := ev_loc e0
        simp only [Sum.inl.injEq] at e0'
        rw [hs0] at e0'; subst e0'
        obtain ⟨vs, hvs, hA⟩ := Cap.args_ok (d.params.drop 1) rest (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu wr e1
        have hA' : ArgsR cx.inp d.params (.n k :: vs) (.w (UInt64.ofNat k) :: wr) := by
          rw [hps]; exact .sh (xs := [.w (UInt64.ofNat k)]) (by simp) (.nt (UInt64.toNat_ofNat_of_lt hk)) hA
        exact (H.selfc i f d hc.1 hf hd hn wr vs h2 hA').call (Cap.EvL.mv d.cj (.cons (.bv hvk) hvs))
  rw [ite_eq_right hn] at he
  rcases hxs : args cxe bs d.params as with _ | xs <;> rw [hxs] at he <;> simp only at he
  · cases he
  simp at he; obtain ⟨rfl, rfl⟩ := he
  rcases h with h | ⟨ws, f, h1, hf, h2⟩
  · obtain ⟨y, hy, hA⟩ := args_cap H d.params as hall bs xs env venv hxs hr hfu hc.2 h
    exact BadL.call ⟨y, mv_mem.2 hy, hA⟩ hbody
  · obtain ⟨vs, hvs, hA⟩ := Cap.args_ok d.params as (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu ws h1
    exact (H.defs i f d hc.1 hf hd hn ws vs h2 hA).call (Cap.EvL.mv d.cj hvs)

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
  have hfv := (hfu.1 fi hfi).1
  have fin {vs xs st} (hK : Kont st = .error .cap) (hvs : Cap.EvL P venv xs vs) (hA : ArgsR cx.inp sps vs st) :
      Any P venv (apps (.c n []) (mv cxe.j (.bv fi :: xs))) := by
    have h := H.kont st vs hK (by rw [hself]; exact hA)
    rw [hself] at h; exact h.call (Cap.EvL.mv cxe.j (.cons (.bv hfv) hvs))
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
    · exact BadL.call ⟨xe, mv_mem.2 (List.mem_cons_of_mem _ (mem_single sps xs hlen hm)), (he0 _ _ _ _ _ _ hee hr hfu hc).1 h⟩ hbody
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
        exact BadL.call ⟨y, mv_mem.2 (List.mem_cons_of_mem _ hy), hA⟩ hbody
      · obtain ⟨ws, hws', hq⟩ := ev_pair (by simpa [Na.erase] using hx0)
        have hq : st = ws := by simpa using hq
        subst hq
        obtain ⟨vs, hvs, hA⟩ := Cap.args_ok sps cs (fun a _ => Cap.node_ok H.fw a) bs xs env venv hxs hr hfu st hws'
        exact fin hK hvs hA
    | _ => simp at he

/-- one field stops where the field stops -/
theorem cap_one {e : Nd} {env} (h : ev cx (.pair [e]) env = .error .cap) : ev cx e env = .error .cap := by
  rcases cap_L (cap_pair h) with h | h
  · exact h
  · simp [evL] at h
/-- a conversion between bytes and words stops where the value stops -/
theorem con_node {b : Bool} {e : Na} (ih : Node P cx cxe k Kont N e) : Node P cx cxe k Kont N (.con b e) := by
  intro bs exp x sh env venv he hr hfu hc
  simp only [emit, bind, Option.bind] at he
  rcases h1 : emit cxe bs (some .uw) e with _ | ⟨y, s⟩ <;> rw [h1] at he <;> simp only at he
  · cases he
  split at he
  case isFalse => cases he
  cases he
  have hc' : callsLt N e.erase = true := by cases b <;> simpa [Na.erase, ParSpec.hide, callsLt, callsLtL] using hc
  have ih := ih _ _ _ _ _ _ h1 hr hfu hc'
  cases b with
  | false =>
    refine ⟨fun h => ih.1 (cap_one h), fun st h _ => ?_⟩
    obtain ⟨_, _, h2⟩ := Cap.ev_one h; cases h2
  | true =>
    refine ⟨fun h => ih.1 (cap_one (cap_one (cap_one h))), fun st h _ => ?_⟩
    obtain ⟨_, _, h2⟩ := Cap.ev_one h; cases h2

/-- an operator between two `Nat`s stops at the capacity only where an operand does; at 2^64 it stops in another way -/
theorem nat_node {op a b} (ha : Node P cx cxe k Kont N a) (hb : Node P cx cxe k Kont N b) : Node P cx cxe k Kont N (.nat op a b) := by
  intro bs exp x sh env venv he hr hfu hc
  simp only [emit, bind, Option.bind] at he
  rcases hea : emit cxe bs (some .nt) a with _ | ⟨xa, sa⟩ <;> rw [hea] at he <;> simp only at he
  · cases he
  rcases heb : emit cxe bs (some .nt) b with _ | ⟨xb, sb⟩ <;> rw [heb] at he <;> simp only at he
  · cases he
  split at he
  case isFalse => cases he
  rename_i ho; cases he
  have hn : ∀ r, (Any P venv xa ∨ Any P venv xb) → PEv P venv (binN op xa xb) r := fun r h => by
    refine .bin' (n := binName op) (by rcases ho.2.2 with rfl | rfl | rfl | rfl | rfl <;> decide) (fun hP _ _ _ h1 h2 _ => ?_) fun hP _ _ _ h1 h2 _ => ?_ <;>
      (rcases h with h | h; exact (h.no hP h1).elim; exact (h.no hP h2).elim)
  by_cases h9 : op = 9 ∨ op = 10
  · simp only [Na.erase, ite_eq_left h9] at hc ⊢
    simp only [callsLt, callsLtL, Bool.and_eq_true, and_true] at hc
    refine ⟨fun h r => hn r ?_, fun st h _ => by obtain ⟨_, _, h2⟩ := Cap.ev_one h; cases h2⟩
    exact (cap_bin (cap_one h)).imp (ha _ _ _ _ _ _ hea hr hfu hc.1).1 (hb _ _ _ _ _ _ heb hr hfu hc.2).1
  · simp only [Na.erase, ite_eq_right h9] at hc ⊢
    simp only [callsLt, callsLtL, Bool.and_eq_true, and_true] at hc
    refine ⟨fun h r => hn r ?_, fun st h _ => by obtain ⟨_, _, _, _, h2⟩ := ev_prim h; cases h2⟩
    rcases cap_prim h with h | ⟨_, _, h⟩
    · rcases cap_L h with h | h
      · exact .inl ((ha _ _ _ _ _ _ hea hr hfu hc.1).1 h)
      · rcases cap_L h with h | h
        · exact .inr ((hb _ _ _ _ _ _ heb hr hfu hc.2).1 h)
        · simp [evL] at h
    · have := (cap_push h).1; have := ho.2.2; omega

theorem none_node {e : Na} (h : ∀ bs exp, emit cxe bs exp e = none) : Node P cx cxe k Kont N e := fun bs exp _ _ _ _ he => by rw [h bs exp] at he; cases he

mutual
theorem node (H : Hyp P cx cxe res k Kont N) : ∀ e, Node P cx cxe k Kont N e
  | .const v => fun _ _ _ _ _ _ _ _ _ _ => no_eval (e := .const v) (by simp [Na.erase, ev]) (by simp [Na.erase, ev])
  | .loc s w => fun _ _ _ _ _ _ _ _ _ _ => no_eval (e := .loc s w) (by simp only [Na.erase, ev]; split <;> simp) (by simp only [Na.erase, ev]; split <;> simp)
  | .bin _ a b => bin_node (node H a) (node H b)
  | .nat _ a b => nat_node (node H a) (node H b)
  | .ite _ a b t e => ite_node H (node H a) (node H b) (node H t) (node H e)
  | .letE _ _ _ v b => let_node H (node H v) (node H b)
  | .pair [] => none_node fun _ _ => by unfold emit; rfl
  | .pair [a] => none_node fun _ _ => by unfold emit; rfl
  | .pair [a, b] => pair_node (node H a) (node H b)
  | .pair (_ :: _ :: _ :: _) => none_node fun _ _ => by unfold emit; rfl
  | .call _ as => call_node H (nodeL H as)
  | .prim _ as => prim_node H (nodeL H as)
  | .blt _ as => blt_node H (nodeL H as)
  | .con _ e => con_node (node H e)
  | .nil l => nil_node l
  | .loop _ _ => none_node fun _ _ => by unfold emit; rfl
  | .cont (.pair cs) => cont_node H (node H (.pair cs)) (fun cs' h => by cases h; exact nodeL H cs)
  | .cont (.const v) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.nat o a b) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.blt p as) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.con b e) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_node H (node H _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_node H (node H _) (fun _ h => by cases h)
theorem nodeL (H : Hyp P cx cxe res k Kont N) : ∀ (as : List Na), ∀ a ∈ as, Node P cx cxe k Kont N a
  | [] => fun _ h => by cases h
  | a :: as => List.forall_mem_cons.2 ⟨node H a, nodeL H as⟩
end

/-! ## defs -/
mutual
theorem selfOkS_lt (n : Nat) : ∀ e, selfOkS n e = true → callsLt (n + 1) e = true
  | .const _, _ => rfl
  | .loc _ _, _ => rfl
  | .bin _ a b, h => by simp only [selfOkS, callsLt, Bool.and_eq_true] at *; exact ⟨selfOkS_lt n a h.1, selfOkS_lt n b h.2⟩
  | .ite _ a b t e, h => by
    simp only [selfOkS, callsLt, Bool.and_eq_true] at *
    exact ⟨⟨⟨selfOkS_lt n a h.1.1.1, selfOkS_lt n b h.1.1.2⟩, selfOkS_lt n t h.1.2⟩, selfOkS_lt n e h.2⟩
  | .letE _ _ x b, h => by simp only [selfOkS, callsLt, Bool.and_eq_true] at *; exact ⟨selfOkS_lt n x h.1.2, selfOkS_lt n b h.2⟩
  | .pair cs, h => by simp only [selfOkS, callsLt] at *; exact selfOkSL_lt n cs h
  | .call i as, h => by
    rw [selfOkS_call] at h
    simp only [callsLt, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hi : i = n
    · rw [ite_eq_left hi] at h
      obtain ⟨rest, has, hr⟩ := selfArgs h
      exact ⟨by omega, selfOkSL_lt n as (by rw [has]; simp [selfOkSL, selfOkS, hr])⟩
    · rw [ite_eq_right hi] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨by omega, selfOkSL_lt n as h.2⟩
  | .prim _ as, h => by simp only [selfOkS, callsLt] at *; exact selfOkSL_lt n as h
  | .loop _ _, h => by simp only [selfOkS] at h; cases h
  | .cont e, h => by simp only [selfOkS, callsLt] at *; exact selfOkS_lt n e h
theorem selfOkSL_lt (n : Nat) : ∀ es, selfOkSL n es = true → callsLtL (n + 1) es = true
  | [], _ => rfl
  | c :: cs, h => by simp only [selfOkSL, callsLtL, Bool.and_eq_true] at *; exact ⟨selfOkS_lt n c h.1, selfOkSL_lt n cs h.2⟩
end

/-- a def's meaning calls itself: the depth index is gone (from `defMeanR_stable`) -/
theorem defMeanX_fix {inp κ ms} {d : DefA} (h : SelfOK ms.length d = true) (ws : List W) :
    defMeanX inp κ ms d ws = defMean inp κ (ms ++ [defMeanX inp κ ms d]) d ws := by
  have hst := defMeanR_stable inp κ ms d h
  unfold SelfOK at h
  split at h
  · rename_i z s hb
    simp only [Bool.and_eq_true] at h
    have hD : ∀ ps, defMeanX inp κ ms d ps = defMeanR inp κ ms d (depthOf ps) ps := fun ps => by simp only [defMeanX, depthD, hb]
    rw [hD, defMeanR_eq]
    suffices hev : ∀ k : Nat, ev ⟨inp, κ, ms ++ [selfE inp κ ms d (depthOf ws)]⟩ d.body (ws ++ List.replicate k (.w 0)) =
        ev ⟨inp, κ, ms ++ [defMeanX inp κ ms d]⟩ d.body (ws ++ List.replicate k (.w 0)) by
      simp only [defMean, hev]
    intro k
    rw [hb]; simp only [ev]
    split
    · rename_i n rest' henv
      rw [loopRun_self h.1 h.2 n.toNat ?_ n.toNat (Nat.le_refl _)]
      intro m hm rest
      rcases ws with _ | ⟨p, ps'⟩
      · rcases k with _ | k
        · cases henv
        · simp only [List.nil_append, List.replicate_succ, List.cons.injEq, W.w.injEq] at henv
          rw [← henv.1] at hm; simp at hm
      · simp only [List.cons_append, List.cons.injEq] at henv
        have hdep : depthOf (.w (UInt64.ofNat m) :: rest) = m + 1 := by
          simp only [depthOf, UInt64.toNat_ofNat_of_lt' (show m < 2 ^ 64 by have := n.toNat_lt; omega)]
        rw [hD, henv.1]
        exact hst _ n.toNat (by omega)
    · rfl
  · simp only [defMeanX, defMeanR_eq, defMean, ev_ext inp κ ms _ d.body _ h]

theorem cap_val {o : Out} (h : val o = .error .cap) : o = .error .cap := by
  rcases o with e | (x | x)
  · simpa [val] using h
  · simp [val] at h
  · simp [val] at h

theorem cap_defMean {inp κ ms d ws} (h : defMean inp κ ms d ws = .error .cap) :
    ev ⟨inp, κ, ms⟩ d.body (ws ++ List.replicate (d.nslots - d.npw) (.w 0)) = .error .cap := by
  simp only [defMean] at h
  split at h
  · refine cap_val ?_
    rcases h1 : val (ev ⟨inp, κ, ms⟩ d.body (ws ++ List.replicate (d.nslots - d.npw) (.w 0))) with e | r <;> rw [h1] at h <;>
      simp only [bind, Except.bind] at h
    · cases h; exact h1
    · split at h <;> cases h
  · cases h

theorem cap_loop {cx z s env} (h : ev cx (.loop z s) env = .error .cap) :
    ∃ n rest, (env = .w n :: rest) ∧ (loopRun (fun e => ev cx z e) (fun e => ev cx s e) n.toNat env = .error .cap) := by
  simp only [ev] at h
  split at h
  · rename_i n rest
    refine ⟨n, rest, rfl, ?_⟩
    rcases h1 : loopRun (fun e => ev cx z e) (fun e => ev cx s e) n.toNat (.w n :: rest) with e | r <;> rw [h1] at h <;>
      simp only [bind, Except.bind, pure, Except.pure] at h
    · cases h; rfl
    · cases h
  · cases h

theorem cap_succ {fz fs : List W → Out} {m env} (h : loopRun fz fs (m + 1) env = .error .cap) :
    ∃ env1, (setSlots env 0 [.w (UInt64.ofNat m)] = .ok env1) ∧
      ((fs env1 = .error .cap) ∨ (∃ st, (fs env1 = .ok (.inr st)) ∧ ((setSlots env1 1 st).bind (loopRun fz fs m) = .error .cap))) := by
  simp only [loopRun] at h
  rcases h1 : setSlots env 0 [.w (UInt64.ofNat m)] with e | env1 <;> rw [h1] at h <;> simp only [bind, Except.bind] at h
  · unfold setSlots at h1; split at h1 <;> cases h1; cases h
  refine ⟨env1, rfl, ?_⟩
  rcases h2 : fs env1 with e | (r | st) <;> rw [h2] at h <;> simp only [pure, Except.pure] at h
  · cases h; exact .inl rfl
  · cases h
  · exact .inr ⟨st, rfl, h⟩

def DefsCap (P : Prog) (cx : Ctx) (ds : List DefI) (N : Nat) : Prop :=
  ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), i < N → cx.defs[i]? = some f → ds[i]? = some d →
    ∀ ws vs, f ws = .error .cap → ArgsR cx.inp d.params vs ws → AnyCall P (nameS d.name) (mv d.cj vs)
def Look (P : Prog) (ds : List DefI) (N : Nat) : Prop := ∀ (i : Nat) (d : DefI), i < N → ds[i]? = some d → ∃ body, P.lookup (nameS d.name) = some body

/-- **a def that stops at the capacity has no bounded value** (`G`: its meaning, last in the context) -/
theorem def_cap {P : Prog} {inp : List UInt8} {ms : List (List W → Except Stop (List W))} {ds : List DefI} {di : DefI} {da : DefA} {b : Na}
    {t body : X} {G : List W → Except Stop (List W)} (hin : inp.length < 2 ^ 64) (hG : ∀ ws, G ws = defMean inp κC (ms ++ [G]) da ws)
    (hdefs : Cap.DefsHyp P ⟨inp, κC, ms ++ [G]⟩ ds) (hcap : DefsCap P ⟨inp, κC, ms ++ [G]⟩ ds ms.length) (hlook : Look P ds (ms.length + 1))
    (hself : SelfOK ms.length da = true) (hdi : ds[ms.length]? = some di) (hb : b.erase = da.body) (he : emitDef ds di b = some (t, body))
    (hl : P.lookup (nameS di.name) = some body) :
    ∀ ws vs, G ws = .error .cap → ArgsR inp di.params vs ws → AnyCall P (nameS di.name) (mv di.cj vs) := by
  have hgi : ∀ f, (ms ++ [G])[ms.length]? = some f → f = G := fun f h => by simpa using h.symm
  have hGe : ∀ ws, G ws = .error .cap → ev ⟨inp, κC, ms ++ [G]⟩ b.erase (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) = .error .cap :=
    fun ws h => by rw [hb]; exact cap_defMean ((hG ws).symm.trans h)
  have hstrip : ∀ {vs ws}, ArgsR inp di.params vs ws → ∀ x, strip (mv di.cj vs).length (lamX (mv di.cj di.params) x) = some x :=
    fun hA x => by rw [mv_length, hA.len, ← mv_length di.cj di.params]; exact Cap.strip_lamX _ x
  have henv : ∀ {vs ws}, ArgsR inp di.params vs ws → EnvR inp (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) (binders 0 di.params []) vs.reverse :=
    fun hA => by simpa using Cap.params_env hA 0 [] [] _ (by simp) .nil
  have hfue : ∀ {vs ws}, ArgsR inp di.params vs ws →
      Cap.FuelAll (binders 0 di.params []) vs.reverse (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) := fun {vs ws} hA => by
    simpa using Cap.fuelAll_params hA 0 [] [] (ws ++ List.replicate (da.nslots - da.npw) (.w 0)) (by simp) ⟨rfl, by simp⟩
  -- expressions that call only the defs before this one
  have low : ∀ k, Hyp P ⟨inp, κC, ms ++ [G]⟩ ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ di.res k
      (fun _ => .error .stuck) ms.length := fun k =>
    ⟨⟨⟨hin, Nat.le_refl _⟩, (by decide : κC < 2 ^ 64), hdefs, fun _ _ _ h => by cases h⟩, Nat.le_refl _, fun i d hi => hlook i d (by omega), fun i f d hi hf hd _ => hcap i f d hi hf hd,
      fun i f d hi hf hd _ ws vs h hA => hcap i f d hi hf hd _ _ h hA, ⟨_, hl⟩, fun _ _ h => by cases h⟩
  by_cases hlp : ∃ z s, b = .loop z s
  · obtain ⟨z, s, rfl⟩ := hlp
    have hlt : (callsLt ms.length z.erase = true) ∧ (callsLt (ms.length + 1) s.erase = true) := by
      unfold SelfOK at hself; rw [← hb] at hself
      simp only [Na.erase, Bool.and_eq_true] at hself
      exact ⟨hself.1, selfOkS_lt _ _ hself.2⟩
    unfold emitDef at he
    simp only at he
    split at he
    · cases he
    rename_i hhd
    rcases hz : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;>
      rw [hz] at he <;> simp only [bind, Option.bind] at he
    · cases he
    rcases hs : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;>
      rw [hs] at he <;> simp only at he
    · cases he
    split at he
    case isFalse => cases he
    rename_i hc; simp at he; obtain ⟨-, rfl⟩ := he
    obtain ⟨hzs, hss, -⟩ := hc
    obtain ⟨sps, hps⟩ : ∃ sps, di.params = .fuel :: sps := by
      rcases h : di.params with _ | ⟨p, sps⟩
      · rw [h] at hhd; simp at hhd
      · rw [h] at hhd; simp at hhd; subst hhd; exact ⟨sps, rfl⟩
    generalize hB : apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) (shTy di.res), .bv ((mv di.cj (binders 0 di.params []).reverse).length - 1 - di.cj), zx, .lam (.c "Nat" []) sx] = B at hl
    -- `Good m`: at fuel m, a loop that stops has no bounded value
    let Good (m : Nat) : Prop := ∀ (env : List W) (svs : List V), EnvR inp env (binders 0 di.params []) (svs.reverse ++ [.n m]) → svs.length = sps.length →
      Cap.FuelAll (binders 0 di.params []) (svs.reverse ++ [.n m]) env →
      loopRun (fun e => ev ⟨inp, κC, ms ++ [G]⟩ z.erase e) (fun e => ev ⟨inp, κC, ms ++ [G]⟩ s.erase e) m env = .error .cap → Any P (srcV di.cj (svs.reverse ++ [.n m])) B
    have callOf : ∀ m svs, svs.length = sps.length → Any P (srcV di.cj (svs.reverse ++ [.n m])) B → AnyCall P (nameS di.name) (mv di.cj (.n m :: svs)) := fun m svs hsv h => by
      refine ⟨_, _, hl, ?_, by simpa [srcV] using h⟩
      rw [show (mv di.cj (V.n m :: svs)).length = (mv di.cj di.params).length by rw [mv_length, mv_length, hps]; simp [hsv]]; exact Cap.strip_lamX _ _
    have fromG : ∀ m, m < 2 ^ 64 → Good m → ∀ ws vs, G (.w (UInt64.ofNat m) :: ws) = .error .cap → ArgsR inp di.params (.n m :: vs) (.w (UInt64.ofNat m) :: ws) →
        AnyCall P (nameS di.name) (mv di.cj (.n m :: vs)) := by
      intro m hm hgood ws vs h hA
      obtain ⟨n, rest, he, hrun⟩ := cap_loop (by simpa [Na.erase] using hGe _ h)
      simp only [List.cons.injEq, W.w.injEq] at he
      obtain ⟨hn, -⟩ := he; subst hn
      rw [UInt64.toNat_ofNat_of_lt' hm] at hrun
      have hlen : vs.length = sps.length := by have := hA.len; rw [hps] at this; simpa using this
      exact callOf m vs hlen (hgood _ vs (by simpa using henv hA) hlen (by simpa using hfue hA) (by simpa using hrun))
    have hidx : ∀ (svs : List V) (m : Nat), svs.length = sps.length → 
        (srcV di.cj (svs.reverse ++ [V.n m]))[(mv di.cj (binders 0 di.params []).reverse).length - 1 - di.cj]? = some (.n m) := by
      intro svs m h
      rw [show (mv di.cj (binders 0 di.params []).reverse).length - 1 = svs.length by simp [mv_length, Cap.binders_len, hps, h]]; exact srcV_idx _ _ _
    have good : ∀ m, m < 2 ^ 64 → Good m := by
      intro m
      induction m with
      | zero =>
        intro _ env svs hr hsv hfx hrun
        obtain ⟨k, hk⟩ := (hfx.src di.cj).at
        simp only [loopRun] at hrun
        subst hB
        exact fun r => .natZ (Cap.Ev.bv (hidx svs 0 hsv)).pev ((node (low k) z _ _ _ _ env _ hz (hr.src di.cj) hk hlt.1).1 (cap_val hrun) r)
      | succ m ih =>
        intro hm env svs hr hsv hfx hrun
        have ihm := ih (by omega)
        obtain ⟨env1, h1, hcase⟩ := cap_succ hrun
        have hs1 : (env1.drop 0).take 1 = [.w (UInt64.ofNat m)] := by simpa using setSlots_at h1
        have hbig : ∀ b ∈ binders 0 di.params [], (∃ sh, b.2 = .sh sh) → 0 + [W.w (UInt64.ofNat m)].length ≤ b.1 := by
          intro b hb ⟨sh, hsh⟩
          rw [hps] at hb; simp only [binders] at hb
          rcases Cap.binders_slot 1 sps [(0, .fuel)] b hb with h | h
          · simp at h; rw [h] at hsh; cases hsh
          · simpa using h
        have hr1 : EnvR inp env1 ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (.n m :: srcV di.cj (svs.reverse ++ [.n (m + 1)])) := .fuel ((hr.frame_above h1 hbig).src di.cj)
        have hfu : FuelAt ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (.n m :: srcV di.cj (svs.reverse ++ [.n (m + 1)])) env1 m :=
          Cap.FuelAt.head (by omega) hs1 (hfx.src di.cj) fun s hs => setSlots_frame_above h1 (by simp only [List.length_singleton]; omega)
        -- the next round's environment
        have next : ∀ {st vs env2}, setSlots env1 1 st = .ok env2 → ArgsR inp (di.params.drop 1) vs st → (vs.length = sps.length) ∧
            (EnvR inp env2 (binders 0 di.params []) (vs.reverse ++ [.n m])) ∧ Cap.FuelAll (binders 0 di.params []) (vs.reverse ++ [.n m]) env2 := by
          intro st vs env2 h2 hA
          rw [hps] at hA ⊢; simp only [List.drop_succ_cons, List.drop_zero, binders] at hA ⊢
          have hs2 : (env2.drop 0).take 1 = [.w (UInt64.ofNat m)] := by rw [setSlots_frame h2 (s' := 0) (w := 1) (by omega)]; exact hs1
          exact ⟨hA.len, Cap.params_env hA 1 [(0, .fuel)] [.n m] env2 (by simpa using setSlots_at h2) (.fuel .nil),
            Cap.fuelAll_params hA 1 [(0, .fuel)] [.n m] env2 (by simpa using setSlots_at h2)
              (Cap.FuelAll.cons (bs := []) (venv := []) ⟨rfl, by simp⟩ fun _ => ⟨m, rfl, by omega, hs2⟩)⟩
        let Kont : List W → Except Stop (List W) := fun st => (setSlots env1 1 st).bind
          (loopRun (fun e => ev ⟨inp, κC, ms ++ [G]⟩ z.erase e) (fun e => ev ⟨inp, κC, ms ++ [G]⟩ s.erase e) m)
        have H : Hyp P ⟨inp, κC, ms ++ [G]⟩ ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ di.res m Kont (ms.length + 1) := by
          refine ⟨⟨⟨hin, Nat.le_refl _⟩, (by decide : κC < 2 ^ 64), hdefs, fun st r vs hk hA => ?_⟩, Nat.le_refl _, hlook, fun i f d hi hf hd hne ws vs h hA => ?_,
            fun i f d hi hf hd _ ws vs h hA => ?_, ⟨_, hl⟩, fun st vs hk hA => ?_⟩
          · simp only [Kont] at hk
            rcases h2 : setSlots env1 1 st with _ | env2 <;> rw [h2] at hk <;> simp only [Except.bind] at hk
            · cases hk
            obtain ⟨n1, n2, n3⟩ := next h2 hA
            obtain ⟨v, hv, hR⟩ := Cap.fuelLoop_ok ⟨hin, Nat.le_refl _⟩ (by decide : κC < 2 ^ 64) hdefs hps hz hs hzs hss (hB ▸ hl) m env2 vs r n2 n1 n3 (by omega) hk
            refine ⟨v, ⟨_, _, hl, ?_, by rw [hB] at hv; simpa [srcV] using hv⟩, hR⟩
            rw [show (mv di.cj (V.n m :: vs)).length = (mv di.cj di.params).length by rw [mv_length, mv_length, hps]; simp [n1]]; exact Cap.strip_lamX _ _
          · refine hcap i f d ?_ hf hd ws vs h hA
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
            · exact h'
            · rw [hdi] at hd; cases hd; exact absurd rfl hne
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
            · exact hcap i f d h' hf hd _ _ h hA
            · rw [hdi] at hd; cases hd; cases hgi f hf
              exact fromG m (by omega) ihm ws vs h hA
          · simp only [Kont] at hk
            rcases h2 : setSlots env1 1 st with e | env2 <;> rw [h2] at hk <;> simp only [Except.bind] at hk
            · unfold setSlots at h2; split at h2 <;> cases h2; cases hk
            obtain ⟨n1, n2, n3⟩ := next h2 hA
            exact callOf m vs n1 (ihm env2 vs n2 n1 n3 hk)
        have hn := node H s _ _ _ _ env1 _ hs hr1 hfu hlt.2
        subst hB
        refine fun r => .natS (Cap.Ev.bv (hidx svs (m + 1) hsv)).pev ?_
        rcases hcase with h | ⟨st, h, hK⟩
        · exact hn.1 h r
        · exact hn.2 st h hK r
    intro ws vs h hA
    have hA0 := hA
    rw [hps] at hA
    rcases hA with _ | _ | @⟨p, ps, v0, svs, xs, ws', hp0, h0, hA'⟩
    rcases h0 with _ | _ | _ | @⟨k, u, hu⟩
    have hk : k < 2 ^ 64 := hu ▸ u.toNat_lt
    have hu' : u = UInt64.ofNat k := by rw [← hu, UInt64.ofNat_toNat]
    subst hu'
    exact fromG k hk (good k hk) ws' svs (by simpa using h) (by simpa using hA0)
  · have hlt : callsLt ms.length b.erase = true := by
      unfold SelfOK at hself; rw [← hb] at hself
      cases b with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hlp
      | con h e => cases h <;> simpa [Na.erase, ParSpec.hide] using hself
      | nat op a b => by_cases h9 : op = 9 ∨ op = 10 <;> simpa [Na.erase, h9] using hself
      | blt p as =>
        rcases (by omega : p = 2 ∨ p = 3 ∨ (p ≠ 2 ∧ p ≠ 3)) with rfl | rfl | ⟨h2, h3⟩ <;> simp_all [Na.erase, bltNd]
      | _ => simpa [Na.erase] using hself
    have he' : (do
        let (bx, bsh) ← emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) b
        if bsh = some di.res then some (piX (mv di.cj di.params) (shTy di.res), lamX (mv di.cj di.params) bx) else none) = some (t, body) := by
      cases b with
      | loop z s => exact absurd ⟨z, s, rfl⟩ hlp
      | _ => unfold emitDef at he; exact he
    rcases heb : emit ⟨ds, (nameS di.name, di.params.drop 1), di.res, di.cj, di.params.head? == some .fuel⟩ (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;>
      rw [heb] at he' <;> simp only [bind, Option.bind] at he'
    · cases he'
    split at he'
    · simp at he'; obtain ⟨-, rfl⟩ := he'
      intro ws vs h hA
      obtain ⟨k, hk⟩ := ((hfue hA).src di.cj).at
      exact ⟨_, _, hl, hstrip hA bx, by simpa [srcV] using (node (low k) b _ _ _ _ _ _ heb ((henv hA).src di.cj) hk hlt).1 (hGe ws h)⟩
    · cases he'

/-! ## programs -/
theorem means_prefix (inp κ) : ∀ (as : List DefA) (ms : List (List W → Except Stop (List W))), ∃ r, means inp κ ms as = ms ++ r
  | [], ms => ⟨[], by simp [means]⟩
  | d :: as, ms => by obtain ⟨r, h⟩ := means_prefix inp κ as (ms ++ [defMeanX inp κ ms d]); exact ⟨_ :: r, by simp only [means, h]; simp; rfl⟩
theorem prog_cap {P : Prog} {inp : List UInt8} {ds : List DefI} (hin : inp.length < 2 ^ 64) :
    ∀ (as : List DefA) (ms : List (List W → Except Stop (List W))) (st : Sd) (o' : List (String × X × X)),
      emitAll ds ms.length as st = some o' → (∀ n t x, (n, t, x) ∈ o' → P.lookup n = some x) →
      (∀ (i : Nat) (d : DefA), as[i]? = some d → SelfOK (ms.length + i) d = true) →
      Cap.DefsHyp P ⟨inp, κC, ms⟩ ds → DefsCap P ⟨inp, κC, ms⟩ ds ms.length → Look P ds ms.length →
      DefsCap P ⟨inp, κC, means inp κC ms as⟩ ds (ms.length + as.length)
  | [], ms, _, _, _, _, _, _, hc, _ => by simpa [means] using hc
  | da :: as, ms, st, o', he, hlk, hso, hd, hc, hlo => by
    have he0 := he
    unfold emitAll at he
    split at he
    · cases he
    rename_i hid
    rcases ha : annot da.body st with _ | ⟨b, st1⟩ <;> rw [ha] at he <;> simp only [bind, Option.bind] at he
    · cases he
    rcases hdi : ds[ms.length]? with _ | di <;> rw [hdi] at he <;> simp only at he
    · cases he
    rcases hed : emitDef ds di b with _ | ⟨t, x⟩ <;> rw [hed] at he <;> simp only at he
    · cases he
    rcases hrest : emitAll ds (ms.length + 1) as st1 with _ | o2 <;> rw [hrest] at he <;> simp only at he
    · cases he
    simp at he; subst he
    have hl := hlk _ t _ (List.mem_cons_self ..)
    have hself : SelfOK ms.length da = true := by simpa using hso 0 da rfl
    -- the forward direction for this def
    have hd' : Cap.DefsHyp P ⟨inp, κC, ms ++ [defMeanX inp κC ms da]⟩ ds := by
      have h1 := (Cap.prog_inv (P := P) (κ := κC) ⟨hin, Nat.le_refl _⟩ (by decide) (da :: as) ms.length ms st _ he0 hlk rfl hd).2
      obtain ⟨r, hr⟩ := means_prefix inp κC as (ms ++ [defMeanX inp κC ms da])
      simp only [means] at h1; rw [hr] at h1
      exact fun i f d hf => h1 i f d (by simp only at hf ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hf).1]; exact hf)
    have hlo' : Look P ds (ms.length + 1) := fun i d hi hdd => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
      · exact hlo i d h' hdd
      · rw [hdi] at hdd; cases hdd; exact ⟨_, hl⟩
    have hc0 : DefsCap P ⟨inp, κC, ms ++ [defMeanX inp κC ms da]⟩ ds ms.length := fun i f d hi hf hdd =>
      hc i f d hi (by simpa [List.getElem?_append_left hi] using hf) hdd
    have hc' : DefsCap P ⟨inp, κC, ms ++ [defMeanX inp κC ms da]⟩ ds (ms.length + 1) := fun i f d hi hf hdd => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
      · exact hc0 i f d h' hf hdd
      · rw [hdi] at hdd; cases hdd
        have hf' : defMeanX inp κC ms da = f := by simpa using hf
        subst hf'
        exact def_cap hin (defMeanX_fix hself) hd' hc0 hlo' hself hdi (Cap.annot_erase _ _ _ _ ha) hed hl
    have hlen : (ms ++ [defMeanX inp κC ms da]).length = ms.length + 1 := by simp
    have := prog_cap hin as (ms ++ [defMeanX inp κC ms da]) st1 o2 (by rw [hlen]; exact hrest) (fun n t x h => hlk n t x (List.mem_cons_of_mem _ h))
      (fun i d h => by rw [hlen, Nat.add_assoc, Nat.add_comm 1 i]; exact hso (i + 1) d (by simpa using h)) hd' (by rw [hlen]; exact hc') (by rw [hlen]; exact hlo')
    simp only [means]
    rw [hlen, show ms.length + 1 + as.length = ms.length + (da :: as).length by simp; omega] at this
    exact this
end NoStop

/-- **no needless stop**: if the emitted program has a value on `input` within the capacity (`Cap.Ev`: every list that is pushed to is shorter than
2^28), the reference semantics does not stop at the capacity on `input` -/
theorem noCap_of {src : List UInt8} {o} {input : List UInt8} {r : V} (he : emitXs src = .ok o) (hin : input.length < 2 ^ 64)
    (h : Cap.Ev (progOf o) [.l input] mainX r) : NoCap src input := by
  intro p hp hs
  obtain ⟨p', ds, st, dm, hp', hemit, hnd, hn, hm, hmn, hmp, hmr⟩ := emitXs_slice he
  cases hp.symm.trans hp'
  have hP : ∀ n t x, (n, t, x) ∈ o → (progOf o).lookup n = some x := fun n t x h => lookup_of_mem hnd h
  have hso : ∀ (i : Nat) (d : DefA), p[i]? = some d → SelfOK (0 + i) d = true := by
    obtain ⟨ts, hts⟩ := pOf_parses hp; simpa using refParse_selfOK hts
  have hc := NoStop.prog_cap (P := progOf o) hin p [] st o hemit hP hso (fun i f d h => by simp at h) (fun i f d h => by simp at h) (fun i d h => by simp at h)
  have hlen := (Cap.prog_inv (P := progOf o) (κ := κC) ⟨hin, Nat.le_refl _⟩ (by decide) p 0 [] st o hemit hP rfl (fun i f d h => by simp at h)).1
  simp only [Sem] at hs
  rcases hlast : (means input κC [] p).getLast? with _ | f <;> rw [hlast] at hs <;> simp only at hs
  · cases hs
  have hfi : (means input κC [] p)[p.length - 1]? = some f := by rw [List.getLast?_eq_getElem?] at hlast; simpa [hlen] using hlast
  have hpos : p.length - 1 < 0 + p.length := by have := (List.getElem?_eq_some_iff.1 hfi).1; simp only [hlen] at this; omega
  have hf : f [] = .error .cap := by split at hs <;> simp_all
  have hA := hc (p.length - 1) f dm hpos hfi hm [] [.l input] hf (by rw [hmp]; exact .inp .nil)
  rw [hmn, show nameS [109] = "m" by decide, show mv dm.cj [V.l input] = [.l input] by simp [mv]] at hA
  exact (hA.call (env := [.l input]) (xs := [.bv 0]) (.cons (.bv rfl) .nil)).no hn h
end ExprSpec
