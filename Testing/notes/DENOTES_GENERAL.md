# DENOTES_GENERAL: scoping the ∀-program bridge theorem (DENOTES-3)

The per-feature theorems in `bridge/Bridge/Main.lean` cover one program each (`nano_tiny` … `nano_sub`). The
general theorem covers every emitted program. The Lean skeleton is `bridge/Bridge/General.lean`. It builds, uses
std axioms only, and has no `sorry`: each open piece is a named hypothesis.

## 1. The target statement

```lean
theorem general (V : Type w) [SetTheory V] (o : List (String × X × X))      -- any emitted program
    (accepted : Cached.checkDecls .verified pins ds = .ok env)                -- con-leche accepts the export
    (hgen : GenOk o ds = true)                                                -- the export is gen o (Bool, §3)
    : ∃ M : Model V env, CvalParams M ∧
      ∀ inp out, Ev (progOf o) [.l inp] mainX (.l out) →
        ∀ φ ρ, ∃ x, Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr mainX) Y
```

The conclusion is the same as in `nano_input` and the per-step theorems, and it composes with `expr_rv` at `Ev`.
Every hypothesis is about the stream:
* con-leche's acceptance;
* one Bool `GenOk o ds` saying `ds` is the mechanical export of `o`: the prelude, a def plus an equation `n_eq` per
  emitted def, and the separators;
* `natPin ds` and `blocksOk ds` as today.

`GenOk` is computed by `#eval` on the parsed stream, as `recsOk*` is now. It is not kernel-reduced (§4, risk 1).

Skeleton status (`General.general`): the statement is proved from these hypotheses.
* `hsem`/`hthms`: `TabOk`/`EqsOk`/`ThmsOk` for the program's tables. These become consequences of `GenOk`.
* `hcases : Cases …`: the per-rule lemmas (§2).
* `hwf`: well-formedness of the emitted fragment at `mainX`.

Proved in the skeleton:
* the induction over `Ev`/`EvB`/`EvL` (`ev_R`);
* the last step from a conversion to the denotation (`final_of_conv`, generic over any `tab`/`eqs`/`thms`);
* the assembly (`general`);
* the `bv` case (`case_bv`, from typing of value encodings).

## 2. Proof plan: induction on `Ev`, one lemma per rule

Invariant `R env e r`: `Conv tab eqs thms [] (substD (env.map encV) 0 (tr e)) (encV r) (tyV r)`. That is, the emitted
term, with the environment's values substituted, converts in the model engine (`Conv`, sound by `conv_sound`) to the
value's encoding. The encodings are:
* `.w x` ↦ `UInt64.ofNat (lit x.toNat)`;
* `.n k` ↦ `lit k`;
* `.l bs` ↦ `encL bs`;
* `.p a b` ↦ `Prod.mk A B ⟦a⟧ ⟦b⟧`;
* `.b ws` ↦ open (the prelude's buffer type).

`EvB` uses `RB`: `decide c` converts to `Bool.true/false`. `EvL` is pointwise.

| `Ev` rule | lemma | status |
|---|---|---|
| `bv` | substitution reads the value, `Conv.refl` | **proved** (`case_bv`), given typing of encodings |
| `nil` | `refl` (`hty_nil`) | library has it for `NanoLDen.tab`; needs tab monotonicity |
| `litU`/`litN` | `lit64`, `br_litN` | library (step `arith`); needs `Wf`: the instance argument is canonical |
| `bin` `+ * -` | `br_add64`/`br_mul64`/`br_sub64` + `conv_add`/`conv_mul`/`conv_nsub` (induction on literals) | library (steps arith, sub) |
| `bin` `&&& \|\|\| <<< >>>` | prelude `br_and64` … + bitwise Nat on literals (`Nat.bitwise` / `shiftLeft` recursion) | new; S6 is doing `&&&`/`\|\|\|` |
| `iteT`/`iteF` + `EvB` | `ite` → `cond (decide c)`; `decide (a < b)` → `Nat.ble` (`ite_lt`, `conv_ble`); `==` → `Nat.beq` | `<` in library (step ite); `==` new (S6 step a) |
| `prim rd` | `rd` at any index: equations `rd (b :: l) (i+1) = rd l i` + `rd_cons0`/`rd_nil` | index 0 in library; general index new (S6 step e) |
| `prim len` / `len'` | `conv_len` | library (step len); `len'` (Nat) same shape |
| `prim put` | `put o v = o ++ [byte]`: append over `encL` by induction on `o` | `put []` in library; general `o` new |
| `prim bnew/bsize/bget/bset/bpush` | buffer prelude + encoding | new, the largest prim group |
| `call` | the stored `n_eq` (`Conv.inst`) at the argument encodings, then the IH on the callee body | engine has `inst`; needs `substB` = `substD` on λ-free bodies, **and λ support (below)** |
| `lt` (`let`) | β: `(λ x. b) v → b[v]` | **new Conv rule `beta`**, sound in BOTH regimes given `v ∈ ⟦T⟧` (`app pt _ = pt`; regime 0 forces `F v = pt`) |
| `mk` | congruence | library (`cong`) |
| `cases` (`Prod.casesOn`) | prelude iota `Prod.casesOn (Prod.mk a b) f = f a b`, then β twice, then IH | new: needs λ arguments in `Conv.inst` |
| `natZ`/`natS` (fuel loops) | `lit0`/`litS`, prelude iota `Nat.casesOn zero z s = z`, `Nat.casesOn (succ n) z s = s n`, β, IH | `lit0`/`litS` in library; iota + β new. Recursion depth is handled by the `Ev` induction itself (the `call` case), so no fuel lemma is needed |

**The λ piece** is the one real engine extension. Today `HasTy`/`Conv` are binder-free (`sc` rejects λ, `substB`
stops at binders). The general `n_eq = tr body` has λs: let-redexes, `casesOn` minors and motives. Needed:
1. `HasTy.lam` and `sc`/`substB` under binders.
2. `Conv.beta`, sound in both regimes from `Denotes.lam`'s own premise. This avoids any regime fact for applied λs.
3. A regime fact only where a λ is NOT immediately applied, i.e. for motives and minors passed to `casesOn`.
   Building a `Denotes` for such a λ needs `regime ≠ 0` or a body that is constantly `pt`. Two sources:
   - (i) `LamRegime.lam_regime_ne` (done), with stored separators `a = b → False` for each type that occurs. This
     needs two distinct body values. A constant motive body `T` needs only `⟦T⟧ ≠ pt`, which follows from two
     distinct members of `T`: a one-point variant of the lemma, cheap.
   - (ii) Read the λ's derivation out of `Model.mem` of the stored equation, as `LamDemo` does. This is generic but
     needs position tracking.

   Plan: (i) for motives (finitely many types) and (ii) or (i) for minors.

## 3. The generator: emitted `o` → export, and the Bool checks

`gen o` (a Lean function, run by `#eval`; the parser/emitter do not kernel-reduce) produces con-leche records
directly, as an ndjson writer, with no Lean elaboration needed:
* the fixed prelude: the one used by every program, i.e. today's `TinyL` prelude (`rd put len lp …`, `br_*`, iota
  and recursion equations, separators). It is exported once from Lean with lean4export and appended verbatim;
* per emitted def `(n, ty, val)`:
  - `defnDecl n [] (tr ty) (tr val)`;
  - `thmDecl n_eq [] (∀ xs, n xs = tr body)` with value `fun xs => Eq.refl (n xs)`. con-leche checks the δβ step,
    one unfolding, so this is cheap even for big defs.

`GenOk o ds` = `recsOk` generalized: every prelude record and every per-def record of `o` is in `ds` with exactly
the expected type, plus `natPin ds` and `blocksOk ds`. `TabOk`/`ThmsOk` follow as in `NanoLetDen.tabOk`/`thmsOk`:
* the heads table is `preludeTab ++ heads o`;
* `Thm.ok` is checked by `infer` per equation, as a Bool inside `GenOk`.

`Wf o` (canonical instance arguments, the shapes `emit` produces) is a Bool on `o`. It is small and
kernel-decidable per program, or proved once for `emitXs` output from `ExprSpec.emit`'s shape checks.

## 4. Pieces, effort, risks

| piece | effort | notes |
|---|---|---|
| λ in the engine (`HasTy.lam`, `substD`, `Conv.beta`, soundness) | 1–2 days | core; soundness of β is a short `Denotes.lam` argument |
| `Conv.inst` with λ arguments + casesOn iota (Prod, Nat) | 1 day | needs the regime fact for passed λs (§2.3) |
| regime for motives/minors (one-point `lam_regime`, separators in the prelude) | 0.5 day | (i) done for the two-point case |
| per-rule lemmas for the library ops (lit, + * -, <, rd 0, len, ite, let) at general values | 1 day | mostly re-stating library lemmas over `encV`; tab monotonicity lemma |
| new ops: `== & \| << >>`, `rd i`, `put o`, `len'` | 1–2 days | S6 in progress on several |
| buffers (`b*` prims, encoding) | 2 days | largest prim group; can be scoped out first (programs without buffers) |
| `Wf` for `emitXs` output | 0.5–1 day | or a per-program Bool |
| generator `gen o` + `GenOk` + `TabOk/ThmsOk` from it | 1–2 days | the prelude is fixed; per-def records are `tr` |
| typing of encodings (`encTy`) incl. pairs | 0.5 day | |

Risks:
1. **Stream-check size.** `GenOk` on a full stream (30 MB literal for `tinyr`) cannot be kernel-reduced. It stays a
   hypothesis discharged by `#eval`, as today. A per-program closed theorem with no hypotheses but acceptance needs
   a kernel-reducible parser, which is out of scope.
2. **con-leche fuel/time on big defs** (e.g. `g35`): `n_eq` by `Eq.refl` is one δ-step, cheap. The risk is the
   def's own type-check of `tr val` with deep `casesOn` nesting. Measure on the largest compiler def early.
3. **Instance/level canonicity.** `tr` maps level numerals literally. `Wf` must pin instance arguments and levels
   to the prelude's (`instHAdd.{0}` …); the per-step exports already match.
4. **Self-check cost.** con-leche re-checking the bridge itself (§12.4 of DENOTES_SPIKE) is 32k declarations in
   ~1 min. The general proof adds engine lemmas but no data, so this should stay small.
5. **Toolchain split**: the bridge is on 4.35.0-rc3 and `expr_rv` on nano's toolchain. Composition is at the `Ev`
   interface (statement-level), as before.

## 5. Progress on the λ piece (engine)

Done (all std axioms, no sorry):
* `Bridge/Real/Scope.lean`:
  - `wfk` (scope), `substD` (substitution under binders), `den_move`;
  - `regime_never`: binder data `.never` is regime 1.
* `Bridge/Real/EngineLam.lean`:
  - `den_substD`: substitution commutes with `Denotes`;
  - `beta_den`: β is sound in either regime, whatever binder data is stored;
  - `den_reset` + `Reg1`: once every binder is in regime 1, a term denotes what its `resetMeta` does. So a stored
    statement can be used through its declared (`.never`) form, given a `Reg1` fact.
* `Conv.beta`: a rule from a reached redex to `substD [a] 0 b`, covered by `conv_sound`.
* `HasTy.lam`/`HasTy.app`:
  - non-dependent λ and application at `.never`;
  - `sound` is extended (`Γ` is now an index of `HasTy`);
  - λs are built in regime 1 from `Classical.choose` over the body's soundness at each domain point.

Next, in order:
1. **Typing invariant.** β on a `let` needs the body typed under its binder. Carry `HasTy Γ (tr e) T` in `R`
   (`Γ` = the env values' types), with a `HasTy` substitution lemma for closed values. Its source is a Bool `infer`
   (extended to `lam`/`app`) on each stored `n_eq` rhs, run inside `GenOk`.
2. **`instL`.** An instance rule for stored equations with λs. Soundness: `transferN` on the stored statement, with
   the λ side's denotation moved by `den_reset` from the declared `.never` form. Needs `Reg1 φ (stored type)`
   per equation, from `LamRegime` plus prelude separators.
3. **`casesOn`.** A head with binder-carrying telescope types (the minors `∀ a b, motive (mk a b)`). Either
   generalize `head` to `substD`/`wfk`, or use per-result-type iota equations with closed binder types
   (`∀ (z : R) (s : Nat → R) (n : Nat), Nat.casesOn (fun _ => R) (succ n) z s = s n`). The motive λ needs a
   `Reg1` fact (`⟦R⟧ ≠ pt`, one-point `lam_regime`).

### 5.1 Simpler generator normal form (decided)
Tested: con-leche accepts `h_eq : h p = Prod.fst p * Prod.snd p + Prod.fst p` for
`h p := Prod.casesOn (motive := fun _ => UInt64) p (fun a b => a * b + a)` by `rfl`. That needs structure η, and
con-leche accepts it (`TinyEta.lean`, 229 decls). So the generator emits λ-free or *redex-only* stored equations:
* `let x := v; b` ↦ the redex `(λ x. b) v` (kept, so nested lets do not blow up);
* `Prod.casesOn v (λ a b. body)` ↦ `(λ a. (λ b. body) (Prod.snd v)) (Prod.fst v)`: every λ is directly applied.
  `Prod.fst/snd (Prod.mk a b)` iota equations go in the prelude (by `rfl`);
* fuel loops (`Nat.casesOn` at the def's top) ↦ two equations `f 0 xs = z`, `f (n+1) xs = s[n]` (by `rfl`), as
  `lp_zero`/`lp_succ`.

Consequences:
* no `casesOn` head with binder telescopes;
* no motive or minor λ;
* no regime facts (`Reg1`) at all. A directly applied λ denotes the body at the argument whatever its binder data
  (`beta_den`), so the stored redex and its `.never` form have the same value when the argument is in the domain
  (by typing).

Remaining (2) becomes `instL` for redex-only equations. Its soundness is `transferN` on the stored statement, with
the rhs value moved from the `.never` form by that meta-independence. (3) is replaced by the generator's loop
splitting.

Done for (1): `TySubst.hasTy_subst` (typing under substitution of typed closed values) and `GenLet.conv_let` +
`substD_comp` (the `let` step: congruence into the argument, `Conv.beta`, the env-extended substitution).

### 5.2 Decision: λ-lift at export (supersedes `instL`)
Even redex-only stored equations need an `instL` rule and a meta-independence lemma. Both depend on typing, and
`instL` would change `ThmsOk`/`Conv` in every program file. Instead the generator lambda-lifts:
* `let y := v; b` at env depth `n` ↦ an aux def `kᵢ : T_{n-1} → … → T_0 → T → S`, with
  `kᵢ x_{n-1} … x_0 y = N(b)`, and the use site `N(lt v b) = kᵢ (bv (n-1)) … (bv 0) N(v)`;
* `Prod.casesOn v (λ a b. body)` ↦ `kⱼ … (Prod.fst N(v)) (Prod.snd N(v))` (η, accepted, §5.1);
* fuel loops ↦ `f 0 … = N(z)`, `f (n+1) … = N(s)` (as `lp_zero`/`lp_succ`).

Every stored equation (`n_eq`, `kᵢ_eq`, the prelude) is then **λ-free**, so the existing proved `Conv.inst`
(binder-free `substB`) covers calls, lets and destructuring. The invariant becomes
`R env e r := Conv (substB (env.map encV) (N e)) (encV r) (tyV r)`.
* `Ev.lt`: congruence on the last argument (IH for `v`), `kᵢ_eq`, then IH for `b` at `encV a :: env`.
* `Ev.cases`: the same, with `Prod.fst/snd (Prod.mk a b)` prelude equations.
* `Ev.natS`/`natZ`: `f_succ`/`f_zero` with `litS`/`lit0`.

con-leche checks every `kᵢ_eq`/`n_eq` by `rfl` (δβ). The λ engine pieces (`beta_den`, `HasTy.lam`, `TySubst`,
`GenLet`) stay as proved infrastructure; they are not needed on this path.

Next: the normalizer `N : X → Expr` with the aux-def list, the generic `R` over `substB`/`N`, and the `Cases` from
the library lemmas.

### 5.3 Normalizer notes (for the next session)
* Make `N` a pure function so the proof can unfold it:
  - aux-def names come from (def name, path in the body), not a counter;
  - `N` matches `Prod.casesOn`/`let` by nested patterns on `X` (structural).
* **Value-type agreement** is needed. `Conv.inst` types each argument against the aux def's *static* telescope
  (from `let` annotations `tr t`, the λ binder types and def params). So the invariant needs
  `Ev P env e r → tyV r = static type of e`, i.e. evaluation respects the shapes `emit` checks (`ExprSpec.emit`
  rejects ill-shaped programs). Look first for a shape lemma next to `eval_emit` (`Nano/Expr/Correct.lean`); else
  prove it by induction on `Ev` alongside `R`.
* Typing of `N e` instances: `HasTy` of `substB (env.map encV) (N e)` from a per-def Bool `infer` on `N e` in the
  static context (inside `GenOk`), plus `TySubst.hasTy_subst` (binder-free case).

### 5.4 Which `Expr` the theorem certifies, and why lifting is sound
* **The conclusion's `Denotes` is about `tr mainX`**, i.e. `m` applied to the input variable (`m (bvar 0)`), the
  original emitted main expression, unchanged. This is the same as every per-step theorem (`nano_input` …).
* **Each emitted def is stored with its ORIGINAL value**: `defnDecl n (tr ty) (tr val)`, with lets as
  emitted (`.lt` ↦ redex), `Prod.casesOn`, `Nat.casesOn` and λs. The aux defs `kᵢ` are extra constants. They do not
  replace anything.
* **Lifting is justified by con-leche, not by our own lemma.** `n_eq : ∀ xs, n xs = <lifted rhs>` is stored with
  the proof `Eq.refl`, so con-leche checks by its definitional-equality check (δβι, and η for `Prod`) that the
  ORIGINAL `tr val` unfolds to the lifted form. Acceptance then gives, through `Model.mem` + `eq_equality`, that
  the model's `⟦n⟧` satisfies the lifted equation. The model has no δ clause of its own (DENOTES_SPIKE §1):
  *every* link between `⟦n⟧` and its body goes through such a checked equation, lifted or not. So the certified
  object is the original stream's `n`. Lifting only chooses which (checked) equations we read back.
* **No regime facts are needed on this path.** The conclusion never mentions the denotation of a λ: `tr mainX`
  is λ-free, and every equation we read is λ-free.
* **A stronger optional corollary does need regime facts:** `Denotes (tr val) ⟦n⟧`, the def's λ-term itself
  denotes `⟦n⟧`. It would read a stored `n = tr val` (by `rfl`) through `eq_equality`, which needs `⟦tr val⟧` to
  exist and lie in the type. That means a `Denotes.lam` derivation for each binder at its stored annotation,
  i.e. `regime ≠ 0` for each data λ (`LamRegime` + separators, or `den_reset`/`Reg1`). It is not needed for the
  `Ev ↔ Denotes (tr mainX)` statement.

## 6. Where I stopped / next steps (DENOTES-3, paused on the owner's request)
Stopped at: `keep_round1_denotes-3` builds. 11 per-feature theorems (`Bridge.Main`) and the `General` skeleton,
std axioms only, no sorry. The con-leche self-check of the bridge is accepted (32137 decls). The λ engine pieces
are proved (`Scope`, `EngineLam`, `TySubst`, `GenLet`, `Conv.beta`, `HasTy.lam/app`). Design decided: λ-lift at
export (§5.2, justified in §5.4).
Next, in order:
1. A pure normalizer `N : X → Expr` plus the aux-def list (§5.3).
2. The value-type agreement lemma for `Ev`.
3. `R` over `substB`/`N`, and `Cases` from the library lemmas (lit, + * -, <, rd 0, len, ite, call, let, cases, loops).
4. The generator `gen o` + `GenOk`, and `TabOk`/`ThmsOk` from it.
5. New ops: `==` ite, `&&&`/`|||`, shifts, `rd x i`, `put o`, buffers.

## 7. Interface between DENOTES-3 (normalizer, proof) and DENOTES-4 (generator, GenOk) — proposal
`bridge/Bridge/GenNorm.lean` (DENOTES-3) defines:
* `N (tys : List Expr) (e : X) : Expr`: pure and λ-free. `tys` = static env types, innermost first.
  - `.lt _ t v b` ↦ `apps (.const (kname tys e) []) (bvars tys ++ [N tys v])`;
  - `Prod.casesOn A B M v (λ T1. λ T2. body)` ↦ `apps (kname…) (bvars ++ [Prod.fst A B (N v), Prod.snd A B (N v)])`;
  - otherwise as `tr`.
  - `bvars tys = [.bvar (n-1), …, .bvar 0]` (outermost first).
* `kname tys e : Name`: content-addressed (`k.<hash>`). A collision only makes GenOk fail, never unsoundness.
* `auxThms tys e : List Thm` (the engine's `Thm`): every aux equation reachable in `e`. For a let:
  `⟨kname_eq, (tr t :: tys).reverse, L1, S, apps (kname) bvars', N (tr t :: tys) b⟩`. `S` is computed by `infer`.
* `defThms o : List Thm`. Per def `n` (params `Ps`, body `b`): `n_eq : ∀ ps, n ps = N Ps b`. A fuel loop (body
  `Nat.casesOn M (bv fuel) z (λ s)`) gives `n_zero`/`n_succ` (as `lp_zero`/`lp_succ`) instead.
* `allThms o := NanoLDen.thmsP ++ defThms o ++ aux`. `tabG o` = `NanoLDen.tab` plus heads for each def (from `tr ty`)
  and each `kname`.

DENOTES-4 provides `gen o : Array Declaration`:
* the prelude records;
* every emitted def with its ORIGINAL value, `defnDecl n [] (tr ty) (tr val)`;
* every aux def, `defnDecl k [] (piV Ts S) (lamV Ts rhs)`;
* every `t ∈ allThms o` as `thmDecl ⟨t.n, [], t.stmt⟩ (Eq.refl …)`.

DENOTES-4 also provides `GenOk o ds : Bool` (every `allThms` record present, as `recsOk*`, && `natPin` && `blocksOk`),
with `TabOk`/`ThmsOk` derived from it as in `NanoLetDen`.

## 8. Progress (DENOTES-3, resumed 2026-11-30)
All std axioms, no sorry:
* `Bridge/Real/VType.lean`: `xsh` (shape checker incl. let/casesOn annotations, Nat.casesOn only with a bv
  discriminant), `ev_sh` (evaluation respects shapes), `xsh_mono`.
* `Bridge/GenNorm.lean`: `N`, `kname`, `auxEqs`, `defEqs` (`n.eq`, or `n.zero`/`n.succ` with lhs `n (lit 0) …` /
  `n (succ k) …`), `allEqs`, `sigOf`, `sigTy`.
* `Bridge/GenR.lean`:
  - semantic invariant `R` (main branch requires `noNC`; `Nat.casesOn` loop nodes carry their branch);
  - `Cases`, `ev_R`, `final_of_same`, `general`.
* `Bridge/GenCases.lean`:
  - `case_bv`, `case_natZ`, `case_natS`, `case_lt`, `case_call` (plain + loops);
  - `ProgOk`/`BodyOk`, the per-program hypotheses for GenOk.

Remaining fields:
* `Prod.casesOn`: needs `Prod.fst/snd/mk` heads, per-shape `fst_mk`/`snd_mk` equations in `auxEqs`, and an `xsh`
  check `A = shTy l ∧ B = shTy r`;
* `litU`/`litN`: `xsh` canonicity checks (instance, levels, `k < 2^64`) + `lit64`/`br_litN`;
* `bin` (7 ops): `br_*64` + Nat ops on literals + `% 2^64` (generalized `conv_modG`);
* `ite` (`<`, `==`, on UInt64/Nat), `mk`, `nil`;
* prims (`rd i`, `len`, `len'`, `put o`, buffers).
* **Milestone `Bridge.GenMain.general_frag`**: the general theorem for the proved fragment, with no per-rule
  hypotheses. The fragment is variables, `let`, literals, UInt64 `+`/`*`, `[]`, calls and fuel loops.
  - Hypotheses are about the stream and program only: acceptance, `natPin`, `TabOk`/`EqsOk`, `ThmsOk`, `ProgOk`, the
    main's shape check, and `sigFlatB o` (§8.2; `hty` is now proved).
  - `GenR.outside` lists what is not yet covered (`ite`, pairs, prims). Each enters by proving its `Cases` field and
    removing its name from `outside`.
* `put` is in the fragment (`GenPrims.case_put`: induction on the output list, stored `put_cons`).
  `general_frag` now covers variables, `let`, literals, `+`/`*`, `[]`, `put`, calls and fuel loops.

### 8.1 Next steps (to grow the fragment; each removes a name from `GenR.outside`)
1. ~~**`rd x i`**~~ done by EXPR-1 (`GenRd.case_rd`, stored `rd_nil`/`rd_cons_z`/`rd_cons_s`; wired in). Old plan: prelude defs/equations `rd xs i = rdN xs i.toNat`, `rdN [] n = 0`, `rdN (a::l) 0 = a.toUInt64`,
   `rdN (a::l) (n+1) = rdN l n`, `UInt64.toNat (UInt64.ofNat n) = n % 2^64`. Then:
   - `conv_rdN` by induction on the list, with `lit0`/`litS` on the index;
   - `case_rd`, with the new heads in `tab` (a hypothesis like `htabE`).
2. ~~**`len`**~~ done by EXPR-1 (`GenLen.case_len`; wired in). `len'` still open. Old plan, **`len`/`len'`**: library `conv_len` (+ `len'` with `List.length` on Nat).
3. ~~**`ite`** on UInt64 `<`~~ done (§8.3); still open: `ite` on Nat `<` and on `==`. Old plan, **`ite`**: `ite_lt`/`cond_t`/`cond_f`/`conv_ble` from the library, plus a `==` variant (`Nat.beq` recursion). The
   `RB` facts in `Cases.iteT/iteF` already carry the operands.
4. **pairs**: `Prod.mk` head, per-shape `fst_mk`/`snd_mk` equations (generated in `auxEqs`), and an `xsh` check
   `A = shTy l ∧ B = shTy r` on `Prod.casesOn`. `case_cases` is then like `case_lt`, with two env slots.
5. ~~`-`~~ done (`GenOps.bin_sub`, stored `br_sub64` + `conv_nsub`). Still open: `&&&`, `|||`, shifts, buffers.
6. ~~Discharge `hty`~~ done (§8.2).

### 8.2 `hty` discharged via flat values
The old hypothesis `hty : ∀ v, HasTy tab eqs [] (encV encB v) (trS (valSh v))` could not be met: pairs and buffers
have no heads in the tab. Fix:
- `GenR.R`'s main branch now assumes the env is flat (`flatSh (valSh v)` holds for every `v` in it; flat means
  `uw`/`nt`/`ls`).
- `GenR.xsh_flat`: a `noNC` term checked by `xsh` under flat signatures has a flat shape. So let values are flat,
  and call arguments are flat because their shapes are the signature's parameters.
- `GenMain.hty_flat` proves the typing for flat values from `htabE`. `encB` is no longer a parameter.
- New hypothesis of `general_frag`: `sigFlatB o = true` (a Bool check that every def signature is flat).
- When pairs or buffers enter the fragment, widen `flatSh` and add the matching typing lemma.

### 8.3 `ite` on UInt64 `<` (`GenIte.case_ite`)
- `N` lifts each `ite` branch into an aux def: `kbname Γ e true/false`, with equation `kb_eq : ∀ env, kb env = N branch`
  (in `auxEqs`). So the closed instance `ite T (a<b) (decLt a b) (kb_t env) (kb_e env)` is typed whichever branch
  runs.
- `xsh` accepts `ite` only in a canonical form:
  - level `[1]`, `T = shTy s`, and `s` flat;
  - the condition is `@LT.lt UInt64 instLTUInt64 a b`, with both operands UInt64;
  - the instance is `UInt64.decLt a b` with the SAME operands. Programs whose condition operands start with an
    unused `have` (the emitter's `dropHead`) are therefore outside the fragment.
- New hypotheses of `general_frag`:
  - `hGI : GenIte.thmsI ⊆ thms`. These are the per-shape `ite_lt.{u64,nat,lu8}`, `cond_t.*` and `cond_f.*`, i.e. the
    monomorphic instances of TinyG's `ite_lt_gen`/`cond_*_gen`, plus `GenRd.thmsG3`.
  - `hK : GenIte.KbHeads tab thms`: each stored `kb…eq`'s aux def is a head of `tab` at the equation's telescope.
- The proof:
  1. `conv_iteLt` reduces the closed instance to the chosen branch's aux call, and then the stored `kb_eq` gives that
     branch's normal form.
  2. The condition operands are replaced by their values' encodings, by denotation only (`den_ite_swap`).
- `RB` now also carries the operands' `Ev` facts. They rule out the Nat disjunct via `ev_sh`.

### 8.4 Merged from EXPR-1: `len'` (`GenLenN`), bit ops (`GenBits`)
- `binInst` covers all 7 UInt64 operators. The `bin` field is dispatched in `GenMain.cases_frag`, since
  `GenOps.case_bin` was removed.
- New `general_frag` hypotheses:
  - `htabN : GenLenN.tabN ⊆ tab` and `hGN : GenLenN.thmsN ⊆ thms`, for `len'`.
  - `htabB : GenBits.tabB ⊆ tab` and `hGB : GenBits.thmsB ⊆ thms`, for the bit heads and the TinyG bit equations.
- `GenR.outside` is now only pairs (`Prod.mk`, `Prod.casesOn`), buffers, and `Nat.casesOn`. `Nat.casesOn` is handled
  at a fuel loop's top.
- Still open: `ite` on Nat `<` and `==`.

### 8.5 `ite` on Nat `<`
- `iteCond` also accepts `@LT.lt Nat instLTNat a b`, with instance `Nat.decLt a b` on the same operands and both operands
  Nat.
- Stored `ite_ltN.<s>` (from TinyG's `ite_ltN_gen`) is part of `thmsI`.
- New hypothesis `htabI : GenIte.headsI ⊆ tab`, for the heads `instLTNat : LT Nat` and
  `Nat.decLt : Nat → Nat → Decidable (n < m)`.
- Still open: `ite` on `==`. It needs the heads `Eq`/`BEq.beq`/`instBEqOfDecidableEq`/`instDecidableEq*`, and
  `instDecidableEqBool`, whose type is `DecidableEq Bool`, a def that has to be unfolded to apply it.

### 8.6 Buffer infrastructure (the prim cases are not done yet)
- `flatSh .bf = true`. A buffer is encoded as its `List UInt64` literal (`GenMain.encBuf`), which is typed at `List UInt64`
  (`hty_encBuf`) and lifted to `Buf` by the eqs pair `(LU64C, trS .bf)`.
- New hypothesis of `general_frag`: `hbuf : (LU64C, trS .bf) ∈ eqs`. Its EqsOk proof is DENOTES-4's, from the
  stored `buf_eq : Buf = List UInt64`.
- `general_frag` now fixes `encB := encBuf`.
- The `Buf` head (`Buf : Type`) is in `GenIte.headsI`, so it is part of `tabG`. Every ite equation now also comes in a
  `.buf` version.
- Still to do: the `Cases.prim` fields for bnew, bsize, bget, bset and bpush, using TinyG's `bnew_eq`, `bsize_eq`,
  `bget_ofNat`/`bgetN_*`, `bset_ofNat`/`bsetN_*`, `bpush_eq` and `nil_append64`/`cons_append64`. Then those five names
  leave `outside`.

### 8.7 Pairs (`GenIte.case_pmk`, `GenIte.case_cases`)
- Shapes: `baseSh` covers uw, nt, ls and bf. `flatSh` covers the base shapes and pairs of base shapes; nested pairs
  are outside the fragment.
- `xsh` checks `Prod.mk [0,0] [shTy sa, shTy sb, a, b]` with base components, and `Prod.casesOn` with `A = shTy l`,
  `B = shTy r` and binder types `shTy l`/`shTy r`.
- A pair is encoded as `Prod.mk.{0,0} (trS l) (trS r) enc_x enc_y`. It is typed through the `Prod.mk` head, which is
  in `headsI` together with `Prod`, `Prod.fst` and `Prod.snd`.
- `Prod.casesOn` goes through its normal form, the aux call on `env ++ [fst v, snd v]`, with the stored aux equation
  at the components' encodings. The projections use the stored `fst_mk.<l>.<r>` / `snd_mk.<l>.<r>`, 32 records in
  `thmsI` (Lean: `fun a b => rfl`).
- `Cases.pmk` now also carries the operands' `Ev` facts.
- `GenR.outside` is now only the five buffer prims and `Nat.casesOn`. `Nat.casesOn` is handled at a fuel loop's top.

### 8.8 Every `Cases` field is proved (EXPR-1's `GenBuf` merged)
- `GenR.outside = ["Nat.casesOn"]`.
- The fragment is now fixed by the shape checker alone, and the generator runs it.
- Excluded:
  - `ite` on `==`. `instDecidableEqBool : DecidableEq Bool` is applied to 2 args, and the engine has only
    non-dependent application.
  - A `<` whose decidability instance has different operands (`dropHead`).
  - Nested pairs.
- New `general_frag` hypothesis: `hbuf2 : (trS .bf, LU64C) ∈ eqs`. `Thm.ok` now accepts a side typed up to an eqs
  pair (EXPR-1, 33d396b). The buffer equations are stated at `List UInt64`.

### 8.9 `dropHead` instances accepted
- `iteCond` now checks only the head of the instance (`decHead d = "UInt64.decLt"` / `"Nat.decLt"`).
- `N` rebuilds the instance on the normalized condition's operands: `decOf (N c) (N d)`. This is a non-recursive helper,
  so `N` stays structural.
- The stored equations' Lean `rfl` check covers the difference from the emitted instance, since `dropHead` is
  zeta-reduction of unused `have`s.
- Excluded now: only `ite` on `==` and nested pairs.

### 8.10 `ite` on `==` (UInt64 and Nat)
- `iteCond` accepts the emitted `Eq Bool (BEq.beq T (instBEqOfDecidableEq T instDecidableEq{UInt64,Nat}) a b) true`,
  with an instance headed `instDecidableEqBool`.
- `N` (`decOf`) replaces that instance with the stored monomorphic `deq.u64 a b` / `deq.nat a b`
  (`:= instDecidableEqBool _ _`), whose head type is a plain telescope the engine reads.
- Stored equations, in `thmsI`:
  - `ite_beq.<s>` and `ite_beqN.<s>`, instances of TinyG's `ite_beq_gen`/`ite_beqN_gen`, restated with `deq.*`;
  - `beq_zz`/`beq_zs`/`beq_sz`/`beq_ss`, already in TinyG.
- New heads in `headsI`: `Eq`, `DecidableEq`, `BEq.beq`, `instBEqOfDecidableEq`, `instDecidableEqUInt64`,
  `instDecidableEqNat`, `Nat.beq`, `deq.u64`, `deq.nat`.
  - Level-param names: `u` for `Eq` (con-leche pins it as `eqA`; changed from `u_1`), `u_1` for `instBEqOfDecidableEq`, `u` for `BEq.beq` and `DecidableEq`.
  - EXPR-1's CheckGenTabs must confirm them against the export.
- The fragment now excludes only nested pairs.

### 8.11 Nested pairs
- `flatSh` is now recursive: base shapes and pairs of flat shapes.
- Pair types are typed at `Sort 1` through the eqs pair `GenIte.levEq = (Sort (max 1 1), Sort 1)`. This follows the
  exported `Prod : Type u → Type v → Sort (max (u+1) (v+1))`, as EXPR-1 checked.
  `GenIte.levEq_ok` proves its EqsOk clause in every model from con-leche's `Denotes.sort`, with no stored theorem
  and no axiom. New hypothesis of `general_frag`: `hlev : levEq ∈ eqs`.
- `fst_mk.<l>.<r>` / `snd_mk.<l>.<r>` (`GenNorm.fstMkT/sndMkT`, with recursive `shN`) are now emitted per
  `Prod.casesOn` in `auxEqs`, so the generator stores exactly the shapes a program uses. They are gone from `thmsI`.
- Still limited: `ite` must return a base shape, because the ite equations are stored per base shape.

### 8.12 `general_frag` at a glance (current)
For any emitted program `o` and any stream `ds`:
- con-leche accepts `ds`, and `natPin ds`;
- `hsem`: in every `CvalParams` model, `TabOk M tab ∧ EqsOk M eqs`;
- `ThmsOk ds tab eqs thms`: every Thm in `thms` is stored in `ds` and well-formed;
- program checks: `sigFlatB o`, `ProgOk o kf thms`, and the main's `xsh` check `hm`;
- inclusions: `GenTabs.tabG ⊆ tab`, `GenTabs.eqsG ⊆ eqs`, `GenTabs.thmsAll ⊆ thms`;
- `KbHeads tab thms`: the ite-branch aux defs are tab heads.

Conclusion: in a model, every run `Ev (progOf o) [.l inp] mainX (.l out)` makes `tr mainX` denote, at the input's
encoding, the output's encoding.

EqsOk for the `eqsG` pairs beyond `NanoLDen.eqs`:
- the two `Buf` pairs follow from the stored `buf_eq`;
- `levEq` holds by `GenIte.levEq_ok`.

### 8.13 `ite` at any result shape
- `xsh` accepts an `ite` of any flat result shape, pairs included.
- `GenNorm.iteThms s` holds the six records `ite_lt`, `ite_ltN`, `ite_beq`, `ite_beqN`, `cond_t` and `cond_f` at shape
  `s`. They are now emitted per `ite` node in `auxEqs`, with names suffixed by the recursive `shN`. `thmsI` keeps only
  `beq_*` and `GenRd.thmsG3`.
- The conversions take the result type's typing as an argument (`hty_trSF`, through `levEq` for pairs).
- To my knowledge `xsh` now accepts every construct and shape the emitter produces.

### 8.14 `Prod.casesOn` stated at a constructor; con-leche cost experiments
- New normal form: `N(Prod.casesOn v (λ a b. B)) = kc env (N v)`, with the stored `kc.eq : ∀ env a b,
  kc env (Prod.mk a b) = N B` (`GenNorm.casesThm`). `fst_mk`/`snd_mk` are gone. `case_cases` instantiates the equation
  at the pair's encoding and swaps in `N v` by denotation.
- Toy experiments (big = `bigl 100000 x`, a structural Nat loop; Lean 4.35-rc3 kernel/elaborator and con-leche
  `--verified`):

  | equation, proved by `rfl` | Lean | con-leche |
  |---|---|---|
  | P1 `kc x (a, b) = a + b + x` | 0.3 s | 0.03 s |
  | P7 `∀ x p, Prod.casesOn p f = kc x p` | 0.3 s | 0.02 s |
  | P2 `g x = kc x big`, with g's original value `Prod.casesOn big f` | 3.6 s | >100 s |
  | P6 `g x = Prod.casesOn big f`, i.e. g's own unfolding | 3.8 s | >60 s |
  | old form `g x = k2 x big.1 big.2` | 3.1 s | >120 s |
  | P8 `g3 x = kc x big`, with g3's value stored lifted (`kc x big`) | 0.4 s | 0.03 s |

  So an equation that exposes a `casesOn` on an expensive closed scrutinee is costly however it is phrased, as long
  as the def keeps its original value. Equations over variables, or over defs whose stored value is already the
  lifted form, are instant.
- That leaves two options for the compiler instance:
  - (ii) store the program defs and aux defs with their lifted values (`λ ps. N body`, `λ env p. casesOn p (λ a b. N B)`).
    The proof is unaffected, since it never reads stored values.
  - Keep the original values and change con-leche's defeq strategy upstream.
  Option (ii) changes §5.4's "defs stored with ORIGINAL values", so it is the owner's/lead's decision.

### 8.15 Decision: option (ii). This reverses the "ORIGINAL values" point of §5.4
- **Lead's decision (provisional):** con-leche is not changed. Program defs and aux defs are stored with lifted
  (N-form) values. The theorem must still be about the ORIGINAL emitted `Expr`, so a meaning link is required.
- **Why §5.4 is reversed:** §8.14 shows that con-leche checks of equations exposing `Prod.casesOn` on an expensive
  closed scrutinee (a fuel literal) take more than 60–120 s per def when the def keeps its original value. Lifted
  values check in 0.03 s.
- **Link chosen: (b), per-def Lean-kernel proofs that `emitted = N(emitted)`.** (a) is not chosen. (a) would be a
  general semantic theorem over every con-leche model, `Denotes (N e) = Denotes e`, covering the
  let/λ/casesOn/ite semantics. That is days of work.
- **Cost of (b)**, measured on the toy (`g` with its original value `Prod.casesOn (bigl F x) f`, lifted `g3 = kc x (bigl F x)`):

  | proof of `∀ x, g x = g3 x` | F = 3·10⁵ | F = 2²⁴ |
  |---|---|---|
  | kernel `rfl` / `decide`-style defeq | — | 92 s, then OOM |
  | `show <body>` on `g x`, then `rw [kc_def]` (K1) | 11 s | (∝ F) |
  | `rw [g_def, g3_def]` with `g_def : g = fun x => <body> := rfl`, then `rw [kc_def]` (K4/K5) | 0.28 s | 0.29 s |

  The cheap form never whnf's an application of `g`. The delta happens at the bare constant (`g = λ…`). Every other
  step is a rewrite with aux equations over variables (`kc_def : ∀ x p, kc x p = …`). So the cost does not depend on
  the fuel literal.
- **Shape of the per-def proof**, which the generator emits:
  `f_def : f = λ ps. body := rfl`, `fN_def : fN = λ ps. N body := rfl`, then
  `∀ ps, f ps = fN ps := by intro; rw [f_def, fN_def]; simp only [k_defs…]`.
  Here simp only unfolds aux defs forward on the N side only, which is first-order. An open risk is the `decOf`
  instances, which must close by reducible defeq. They are tested on a real def first.
- **Update, same day: measured on a real def. The reversal is not needed (proposal to the lead).** The rewrite
  proof is also cheap in con-leche. The cost in §8.14 came only from proving `n_eq` by `rfl`. Proving `n_eq` by
  rewriting avoids it.
  - Toy (`Testing/denotes_real/TinyK5.lean`, `bigl 100000`): con-leche checks `g_def : g = λ x. <original body> := rfl`
    and `t4 : ∀ x, g x = g3 x` (by `rw`) in 0.000 s each.
  - Real def `C.o29` (`Testing/denotes_real/O29Link.lean`: lets, `==`-ites, `Prod.casesOn` on `o17 16777216 …`).
    `o29_link : C.o29 = C.o29N` is proved by `rw [o29.vdef, o29N.vdef]; funext; simp only [aux defs]`. Lean adds
    about 0.1 s. con-leche `--verified` accepts the export (1432 declarations, incl. `o17`/`o18`) in 0.7 s total.
    Axioms: propext, Classical.choice, Quot.sound.
  - So: **keep §5.4.** Store each def with its ORIGINAL value. Store aux defs with their lifted values (they are new
    constants). Prove `n_eq : ∀ ps, n ps = N body` by a rewrite proof instead of `Eq.refl`. con-leche checks that proof,
    so the certified object is still the original `n`, and no separate Lean-side link is needed.
  - Requirement on the generator: the proofs are Lean tactic output, so the generator emits Lean source (as TinyG
    does). It emits `vdef` (a 6-line `elab`, in O29Link.lean), the aux defs, and `n_eq := by rw [n.vdef]; simp only [aux…]`.
  - Open: `decOf` instances (`deq.u64`/`deq.nat`) in generated Lean source. Add their defs to the `simp only` set.
    Untested.
- **decOf risk tested on C.o29.** O29Link.lean now uses `deq.u64` in every `==`-ite, as N emits it. `simp only`
  alone leaves the goal open, because simp does not rewrite instance arguments, and adding `deq.u64` to the simp set
  has no effect. A closing `rfl` after `simp only` works: the only remaining difference is `deq.u64 a b` against
  `instDecidableEqBool (a == b) true`, over open terms. Lean and con-leche both accept it (1433 declarations, 0.6 s).
  Proof shape for the generator: `rw [n.vdef, nN.vdef]; funext; simp only [aux defs]; rfl`.

### 8.16 `Thm.ok` checks `S : Sort u` up to `eqs`
- DENOTES-4's gap: for a pair-returning def, `Thm.ok` was false on `g.eq`. infer gives `Sort (max 1 1)` for
  `Prod UInt64 UInt64`, but the Thm has `u = L1`, while con-leche accepts it.
- Fix in `Real/Conv.lean`: `Thm.ok` now uses `tyOk … t.S (.sort t.u)` instead of `infer … == some (.sort t.u)`.
  `levEq ∈ eqsG` (`Sort (max 1 1)`, `Sort 1`) then covers pair results. The soundness proof uses `tyOk_sound`.
  `tyOk` holds whenever the old check held, so no previous `ThmsOk` breaks.
- Builds: `Bridge.GenMain`, `General`, `NanoRDen`, `NanoCDen`. `general_frag` axioms are propext, Classical.choice,
  Quot.sound.
## 9. The generator (DENOTES-4, `bridge/Bridge/Gen/*`, branch `keep_round1_denotes-4`)
* `Write`: con-leche `Declaration`s → lean4export-format ndjson lines appended after a prelude stream (fresh ids,
  names/levels/exprs hash-consed). Untrusted: the output is re-parsed by con-leche and compared. Round trip on
  tinyt (drop `m`/`m_eq`, rewrite them, reparse): the same 1538 records, accepted (`GenRoundTrip.lean`).
* `Prog.genDef`: an emitted def ↦ stored def + raw equations.
  - plain def: ORIGINAL value; `n_eq : ∀ ps, n ps = body`.
  - **fuel loops are self-recursive in the emitted `X`** (`emit`'s `.cont` emits `n (bv k) …`), so they cannot be
    stored with their original value (con-leche has no recursive defs; DENOTES_SPIKE §4 saw the same). Stored as
    the `Nat.rec` translation `λ fuel ps. Nat.rec (λ _. Π ps, R) (λ ps. z) (λ k ih ps. s[n k ↦ ih]) fuel ps`;
    `n_zero : ∀ ps, n Nat.zero ps = z[fuel:=Nat.zero]`, `n_succ : ∀ k ps, n (Nat.succ k) ps = s[fuel:=Nat.succ k]`
    (self-calls kept as `n k …`), both `rfl` (iota), accepted. So §5.4's "every def stored with its original
    value" holds for non-loop defs; loop defs carry the translation, and only the checked equations are read.
* `Norm` (= DENOTES-3's `N`): `(eq name, ctx outermost first, raw rhs) ↦ (λ-free rhs, aux defs)`.
  `liftId` (identity, λ-free only) and `LiftRef.liftRef` (a partial, untrusted reference lifter for acceptance
  tests: lets and `Prod.casesOn` ↦ aux defs `k : Γ → … → S := λ Γ …. body`, `k_eq` by `rfl`).
* `Gen`: records. Equation statement = `Thm.stmt` exactly (Ts outermost first, `Eq.{u}` with `u = tyLevel res`:
  `max 1 1` for a pair type, as the engine infers `Prod.{0,0} A B`), proof `fun ctx => Eq.refl lhs`.
* `Check`: `GenOkC K ph pt ds = GenOkS ph pt ds (stream, #eval) && GenOkP K ph pt (program only: `headSc`, no level
  params, `Thm.ok` of every equation; kernel `decide` per program, `Gen.Demo` for arith and loop)`. The general
  prelude table (`preTabL`) is the growth steps' minus the test-program defs (`m f lp` and their equations) plus
  `Prod`/`Prod.mk` (block) and `Prod.fst`/`Prod.snd`. Proved (generic in `ph`/`pt`): `tabOk_gen`, `eqsOk_gen`,
  `thmsOk_gen`, `natPin_gen`.
* `General.general_gen`: `General.general` with `hsem`/`hthms`/`hpin` from `GenOkC`; std axioms. Open: `Cases`, `Wf`.
* Tests (`GenE2E.lean` + `accept_gen.sh`): tiny, arith, ite, len, sub, let, nested let, pair, pair-returning def,
  calls, loop, loop with a `let` in the step: all generated from `emitXs`, accepted by the con-leche binary,
  `GenOkC = true`.
* Blocked: new prelude THEOREMS (`==`-ite, `&&&`/`|||`, shifts, `rd x i`, `put o`, buffer ops, per-type `ite`) need
  Lean-elaborated proof terms in the stream, i.e. an exporter; cloning/building lean4export was refused in this
  session. Defs only (e.g. the buffer prims as `List UInt64` functions) could be written by `Write` directly.
* C itself (`GenC.lean`, `ExprSpec.oC`, 341 defs): `genProg (LiftRef)` produces 1482 defs + 1576 equations
  (12 MB stream) in 17 s. Buffer prims as written defs: `Gen.BufPrelude` (`Buf := List UInt64`, `bnew`, `bsize`,
  `bget`, `bpush`, `len'`; `bset` as its own `List.rec` def, since `List.set` is not in the prelude closure).
  Acceptance is NOT reached: con-leche rejects at `q0` (unknown constant). The constants C uses that the prelude
  stream lacks: `HAnd.hAnd`, `instHAndOfAndOp`, `instAndOpUInt64`, `HOr.hOr`, `instHOrOfOrOp`, `instOrOpUInt64`,
  `HShiftLeft.hShiftLeft`, `instHShiftLeftOfShiftLeft`, `instShiftLeftUInt64`, `HShiftRight.hShiftRight`,
  `instHShiftRightOfShiftRight`, `instShiftRightUInt64`, `instDecidableEqUInt64`. Their closure (BitVec …) needs an
  export, so the `g35` whnfCore-fuel question (§6 item 6) is not reproduced yet.
* `keep_round1_denotes-4-lean435`: `JArmStepA.e40_2` re-proved (decide the literal atom tests, `unfold`, `simp only`)
  instead of `rfl`; on 4.35.0-rc3 `JArmStepA`, `JArmStepAll`, `Main.NativeRelease` build (361 jobs).
* **On DENOTES-3's interface (`Gen.Frag`)**: `genFrag kf o` = program defs (loops as the `Nat.rec` translation) + aux
  defs `k := lamV Ts rhs` (dependencies first) + every `allEqs kf o` equation as an `Eq.refl` theorem.
  `GenOkF K kf o ds` (one Bool) ⇒ every hypothesis of `GenMain.general_frag` except `hty`: `general_gen_frag`
  (std axioms). `ProgOk`/`ProgSh`/`BodyOk`/`hm` are decided by `progOkB` (soundness `progOk_of`, `main_of`); tables
  `fragTab = NanoLDen.tab ++ Prod ++ buffer heads ++ program/aux heads` (`htabE` by `lookup_append_some`).
* `hty` (∀ v, typing of `encV encB v`) is NOT provable for nested pairs: `Prod.mk`'s type arguments are at `Sort 1`,
  a component `Prod.{0,0} A B` infers at `Sort (max 1 1)` (`instantiateLevelParams` does not normalize, and
  `NanoLDen.eqs` has no conversion). `Gen.Hty.hty_flat` proves it for every value without nested pairs (buffers as
  `bpush` chains over `bnew`). Needs a change on the `general_frag` side (restrict `hty`, or a `Sort (max 1 1) = Sort 1`
  type equation).
* `GenFragE2E.lean`: fragment programs (`[]`; calls + lets + u64 `+ *`; a fuel loop with a let) → accepted by the
  binary; every `GenOkF` part true except the prelude-theorem presence (`u64_mod` is not in tinys; it is in
  `TinyG.lean`, waiting for its export `tinyg.ndjson`).
* `TinyG.lean` (to export): the general prelude (TinyS minus `m`; buffers; `u64_mod`; bitwise/shift ops with Nat
  recursion; generic `ite`/`cond`; `Nat.beq`; `rd`/`bget`/`bset` at any index; `put` at any output). Compiles on
  4.35.0-rc3, std axioms.
* **Update (after DENOTES-3 afd1149 / d5c3863)**: `hty` is gone from `general_frag` (replaced by `sigFlatB`), so
  `Gen.Hty` is removed. `GenOkF` = stream presence (prelude `tinyg.ndjson` + `thmsG2`; `put_cons` is `rfl` and written
  by `genFrag`) + heads + `Thm.ok` + `progOkB` + `sigFlatB`. **`general_gen_frag`: accepted + `GenOkF` ⇒ the
  `nano_input`-shaped conclusion, no other hypothesis**, std axioms. On the real prelude (`tinyg.ndjson`):
  frag0 (`[]`), frag1 (calls, lets, `+ *`), frag2 (fuel loop with a let), tiny (`put [] 1`): con-leche accepts and
  `GenOkF = true` (`GenFragE2E.lean`, binary). Programs with `rd` fail only `progOkB` (`rd` is outside the fragment).
* **C's equations in con-leche (bisection, `GenC.lean` slices of 25 equations, tinyg prelude, LiftRef lifter)**:
  C's 1482 defs (341 program + aux) alone: accepted in ~1 s. Equations 0–899 (and most later slices): ~1–2 s per
  slice. Slow or failing slices: 900, 950, 1000, 1375–1550 time out (>20–120 s); 1100–1175, 1250 end in
  `internal error: fuel exhausted: whnfCore` (e.g. `g35_eq_k1_1_eq`, `g42_eq`). Single-equation runs of slice 900:
  only three nested aux equations of `o32` time out.
  Common pattern of every failing equation found: a lifted `Prod.casesOn` (223 of 1482 C defs have one on a
  non-variable scrutinee) whose subterms reach a big-literal Nat recursion: fuel-loop calls at the literal
  16777216 (`o15`/`o16` in `o32`; the loops are stored as `Nat.rec`, so whnf of such a call unrolls 2^24 steps) or,
  for `g35`, `g14`'s comparison with 2097152 (NANO_V2_CG's "KERNEL TRAP": `Nat.ble` unfolded 2^21 deep). con-leche's
  whnfCore fuel is 2^62 (`Kernel/Core.lean:1124`), so "fuel exhausted" means a runaway reduction, not a slow step.
  Tried (reverted): first binding a non-variable scrutinee to a variable (an extra aux `…v`); the new aux equation
  `g42_eq_k1_0_1v_eq` (`casesOn p f` with `p` free) still exhausts the fuel, so the cost is not the scrutinee's whnf
  but the comparison of the bodies, which contain those fuel-literal calls. Not yet located inside con-leche (no
  trace option; `--progress` only). Candidate fixes, not attempted: compare the stored body with the lifted rhs only
  up to δ of the aux defs (store the aux defs with their lifted rhs and the program defs' equations with a
  hand-made `congrArg`-style proof), or hide the fuel literals (`16777216`) behind an opaque-to-whnf def in C's source.
* **On general_frag @f476081** (`Gen.Frag`, `Gen.EqHead`): `fragEqs = GenTabs.eqsG` (outParam; `List UInt64 ↔ Buf` both
  directions from the stored `buf_eq` via `etransfer`; `levEq` by `GenIte.levEq_ok`); table `NanoLDen.tab ++ headsX`:
  `Eq` from the pinned basis block (`EqHead.eq_stored`: a record recognised as the Eq pin installs con-leche's `eqA`,
  level params `[u]`), `Prod`/`Prod.mk` from `blocksOk`, the rest from def records. `GenOkF` adds `eqPin` and
  `eqHeadOk` (headsX's `Eq` entry is `eqHead`; FALSE until GenIte's `Eq` uses `u`, not `u_1`). Per-node `ite`
  equations at new shapes are written as instances of the prelude's `*_gen`; records the prelude already holds are not
  repeated. `general_gen_frag`: acceptance + `GenOkF`, nothing else; std axioms.
* C on @f476081: all 341 defs pass `entryOkB` (xsh + BodyOk), `sigFlatB oC`, `progOkB oC` true.
* On tinyg round 2 (@49f039a): 11 programs (incl. `rd`/`len`/`ite`) — every `GenOkF` part true except the round-3
  records (`deq.u64/nat`, `bnew_L…bpush_L`) and `eqHeadOk`; the binary accepts all but the `==` one (needs `deq.u64`)
  and `loop` (its def `lp` collides with the prelude's).
* **(b′) generator (`Gen.LeanSrc`)**: emits Lean source (TinyG prelude + `gen_vdef` + program defs with ORIGINAL values
  + lifted aux defs + every `allEqs` record, fully explicit). Proof template, found by timing C's defs:
  `intro; rw [n.vdef]; try simp only [aux defs reachable from the rhs, deq.*]; (loops only: try rw [n.vdef]); try rfl`.
  Order matters: `simp` before `rw` (and a second `rw [vdef]` on a big non-loop goal) took >600 s on `C.s3`; the order
  above takes ~1 s. The 5 test sources elaborate in 1–2 s; DENOTES-3's exports of them are accepted by con-leche and
  `GenOkF = true` on all 5 (`GenOkGenl.lean`).
* C as one file: Lean OOM (15 GB) after 4 min. As 18 chunk modules (`GenLeanC.lean`, `build_genc.sh`, 20 defs each):
  chunks 0–9 elaborate in 1–6 s each; chunk 10 fails on `o32.eq`, `o33.eq`, `o38.eq`: `(kernel) deep recursion`. These
  are the defs with nested `Prod.casesOn` on fuel-loop calls (`o14`/`o15`/`o16 16777216 …`). Findings on `o32.eq`:
  default `simp only` rewrites the ORIGINAL side's `Prod.casesOn v f` into `f v.1 v.2` (structure eta / proj), so the
  sides diverge; with `simp (config := { iota := false, proj := false, etaStruct := .none }) only [...]` both sides print
  identically, but the closing `rfl` hits the elaborator's max recursion (also at `maxRecDepth 100000`,
  `--tstack=400000`, 171 s), and the simp proof term itself trips the kernel's deep-recursion check. Next idea (not
  done): hierarchical proofs — one unfolding lemma per aux def (`k env x = <original subterm>`, proved from its children's
  lemmas), so no single proof touches the whole body.
* **Hierarchical proofs (PAUSED, unfinished, lead/owner decision 2026-11-30: no per-program con-leche runs; target is
  CLOSE-B's ∀-program theorem).** State @536d4918: one `unf` lemma per aux (`k env x = <original subterm>`, proved by
  `simp (config := { zeta := false, iota := false, proj := false, etaStruct := .none }) only [k, children's unf, deq.*]; try rfl`),
  every def's eq from its top-level unf lemmas. 5-def chunks: 0–50 elaborate; chunk 51 OOMs on `g35`'s let-aux unf
  lemma (rhs `let x6 := x5; Prod.casesOn (g19 …)`: the closing `rfl` zeta-reduces, then whnfs `g19` = the `Nat.ble`
  2^21 trap). Last edit (untested): let-aux unf rhs is `b[y := x]`, no top-level let; open risk: the parent then
  sees `b[y := N v]` against the original `let y := v; b`. If C is resumed, use DENOTES-3's shape instead
  (`AuxEq2.lean` @4682eea, §8.17).
