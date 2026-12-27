/- NAT-TRIAL: the converse of `Cap.eval_emit`: **if the emitted program has a value within the capacity (`Cap.Ev`), the reference semantics does not stop
at the capacity** (`noCap_of`). Proof idea: at every node, "`Sem` stops at the capacity" implies "the term has no bounded value", said as `∀ r, PEv P env x r`.
So the rules of Res.lean do all inversions, and `Cap.node_ok` (the forward direction) gives the values of the parts that did not stop. -/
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
theorem cap_let_tr {cx s w v b env st} {Kont : List W → Except Stop (List W)} (h : ev cx (.letE s w v b) env = .ok (.inr st)) (_ : Kont st = .error .cap) :
    ∃ x env', (ev cx v env = .ok (.inl x)) ∧ (setSlots env s x = .ok env') ∧ (ev cx b env' = .ok (.inr st)) := by
  obtain ⟨x, env', h1, -, h3, h4⟩ := ev_let h; exact ⟨x, env', h1, h3, h4⟩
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
  defs : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), cx.defs[i]? = some f → cxe.defs[i]? = some d → nameS d.name ≠ cxe.self.1 →
    ∀ ws vs, f ws = .error .cap → ArgsR cx.inp d.params vs ws → AnyCall P (nameS d.name) vs
  selfc : ∀ (i : Nat) (f : List W → Except Stop (List W)) (d : DefI), cx.defs[i]? = some f → cxe.defs[i]? = some d → nameS d.name = cxe.self.1 →
    ∀ ws vs, f (.w (UInt64.ofNat k) :: ws) = .error .cap → ArgsR cx.inp d.params (.n k :: vs) (.w (UInt64.ofNat k) :: ws) → AnyCall P (nameS d.name) (.n k :: vs)
  kont : ∀ st vs, Kont st = .error .cap → ArgsR cx.inp cxe.self.2 vs st → AnyCall P cxe.self.1 (.n k :: vs)

def Node (P : Prog) (cx : Ctx) (cxe : Cx) (k : Nat) (Kont : List W → Except Stop (List W)) (N : Nat) (e : Na) : Prop :=
  ∀ bs exp x sh env venv, emit cxe bs exp e = some (x, sh) → EnvR cx.inp env bs venv → FuelAt bs venv env k → callsLt N e.erase = true →
    ((ev cx e.erase env = .error .cap) → Any P venv x) ∧
    (∀ st, (ev cx e.erase env = .ok (.inr st)) → (Kont st = .error .cap) → Any P venv x)

variable {cx : Ctx} {cxe : Cx} {res : Sh} {k N : Nat} {Kont : List W → Except Stop (List W)}

theorem no_eval {e x env venv} (h1 : ev cx (Na.erase e) env ≠ .error .cap) (h2 : ∀ st, ev cx (Na.erase e) env ≠ .ok (.inr st)) :
    ((ev cx e.erase env = .error .cap) → Any P venv x) ∧ (∀ st, (ev cx e.erase env = .ok (.inr st)) → (Kont st = .error .cap) → Any P venv x) :=
  ⟨fun h => absurd h h1, fun st h _ => absurd h (h2 st)⟩

theorem lc : ∀ op, (binX op (.nat 0) (.nat 0) = binX op (.nat 0) (.nat 0)) := fun _ => rfl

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
end NoStop
end ExprSpec
