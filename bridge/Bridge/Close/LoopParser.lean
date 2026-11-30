/- Bridge.Close.LoopParser (GEN-FACTS): `ParserEarlier` for every parsed program, from EXPR-1's `Calls.pDefs_calls`
(call ids of def `k`'s body are `< k`) and `annot` keeping call ids; hence `emitXs_loop_selfOk` without hypotheses. -/
import Bridge.Close.LoopNsc
import Bridge.Gen.Calls

namespace Bridge.Close
open ExprSpec ParSpec Bridge.Gen.Calls

mutual
theorem clt_annot (n : Nat) : ∀ (x : Nd) (st : Sd) {b : Na} {st' : Sd}, annot x st = some (b, st') →
    (∀ i ∈ callIds x, i < n) → clt n b = true
  | .const _, _, _, _, h, _ => by simp [annot] at h; obtain ⟨rfl, -⟩ := h; rfl
  | .loc _ _, _, _, _, h, _ => by simp [annot] at h; obtain ⟨rfl, -⟩ := h; rfl
  | .bin op a c, st, b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a', s1, t1, h1, c', s2, t2, h2, rfl, -⟩ := h
    simp only [callIds, List.mem_append] at hl
    simp [clt, clt_annot n a _ h1 (fun i hi => hl i (.inl hi)), clt_annot n c _ h2 (fun i hi => hl i (.inr hi))]
  | .ite cc a d t e, st, b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a', s1, t1, h1, d', s2, t2, h2, t', s3, t3, h3, e', s4, t4, h4, rfl, -⟩ := h
    simp only [callIds, List.mem_append] at hl
    simp [clt, clt_annot n a _ h1 (fun i hi => hl i (.inl (.inl (.inl hi)))),
      clt_annot n d _ h2 (fun i hi => hl i (.inl (.inl (.inr hi)))),
      clt_annot n t _ h3 (fun i hi => hl i (.inl (.inr hi))), clt_annot n e _ h4 (fun i hi => hl i (.inr hi))]
  | .letE s w v c, (pr :: ls, ns), b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨v', s1, t1, h1, c', s2, t2, h2, rfl, -⟩ := h
    simp only [callIds, List.mem_append] at hl
    simp [clt, clt_annot n v _ h1 (fun i hi => hl i (.inl hi)), clt_annot n c _ h2 (fun i hi => hl i (.inr hi))]
  | .letE _ _ _ _, ([], _), _, _, h, _ => by simp [annot] at h
  | .pair cs, st, b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨cs', s1, t1, h1, rfl, -⟩ := h
    simp [clt, cltL_annot n cs _ h1 (by simpa [callIds] using hl)]
  | .call i as, st, b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨as', s1, t1, h1, rfl, -⟩ := h
    simp only [callIds, List.mem_cons, forall_eq_or_imp] at hl
    simp [clt, hl.1, cltL_annot n as _ h1 hl.2]
  | .prim p as, st, b, st', h, hl => by
    by_cases hp : p = 5 ∧ as = []
    · obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨ls, ns⟩ := st
      cases ns with
      | nil => simp [annot] at h
      | cons m ns => simp [annot] at h; obtain ⟨rfl, -⟩ := h; rfl
    · have : annot (.prim p as) st = (annotL as st).bind fun r => some (.prim p r.1, r.2) := by
        rcases p with _ | _ | _ | _ | _ | _ | p <;> try rfl
        rcases as with _ | ⟨a, as⟩
        · exact absurd ⟨rfl, rfl⟩ hp
        · rfl
      rw [this] at h
      simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨as', s1, t1, h1, rfl, -⟩ := h
      simp [clt, cltL_annot n as _ h1 (by simpa [callIds] using hl)]
  | .loop z s, st, b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨z', s1, t1, h1, s', s2, t2, h2, rfl, -⟩ := h
    simp only [callIds, List.mem_append] at hl
    simp [clt, clt_annot n z _ h1 (fun i hi => hl i (.inl hi)), clt_annot n s _ h2 (fun i hi => hl i (.inr hi))]
  | .cont e, st, b, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨e', s1, t1, h1, rfl, -⟩ := h
    simp [clt, clt_annot n e _ h1 (by simpa [callIds] using hl)]

theorem cltL_annot (n : Nat) : ∀ (xs : List Nd) (st : Sd) {bs : List Na} {st' : Sd}, annotL xs st = some (bs, st') →
    (∀ i ∈ callIdsL xs, i < n) → cltL n bs = true
  | [], _, _, _, h, _ => by simp [annotL] at h; obtain ⟨rfl, -⟩ := h; rfl
  | a :: as, st, bs, st', h, hl => by
    simp only [annot, annotL, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨a', s1, t1, h1, as', s2, t2, h2, rfl, -⟩ := h
    simp only [callIdsL, List.mem_append] at hl
    simp [cltL, clt_annot n a _ h1 (fun i hi => hl i (.inl hi)), cltL_annot n as _ h2 (fun i hi => hl i (.inr hi))]
end

/-- **`ParserEarlier`** for every program `pDefs` parses from the empty table -/
theorem parserEarlier {fuel f : Nat} {ts : List Tok} {ds : List DefI} {as : List DefA}
    (h : pDefs fuel f [] ts = some (ds, as)) : ParserEarlier as := by
  intro j da b st st' hj ha
  obtain ⟨hid, hlt, -⟩ := pDefs_calls fuel f [] ts h j da hj
  simp only [List.length_nil, Nat.zero_add] at hid
  rw [hid] at hlt
  exact clt_annot j _ st ha hlt

/-- **`selfOk` of every renamed loop succ body**, for every `emitXs`-accepted program, no hypothesis -/
theorem emitXs_loop_selfOk' {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ (ds : List DefI) (ns : List (List Nat)) (as : List DefA) (st : Sd), emitAllL ds 0 ns as st = some o ∧ ds.length = as.length ∧
      ∀ j, j < as.length → ∃ di ty v nat b, ds[j]? = some di ∧ o[j]? = some (nameS di.name, ty, v) ∧
        emitDef ds nat di b = some (ty, v) ∧
        ∀ z s, b = .loop z s → ∃ zx sx k, v = lamX di.params (ExprSpec.apps (.c "Nat.casesOn" [1])
          [.lam (.c "Nat" []) (shTy di.res), .bv k, zx, .lam (.c "Nat" []) sx]) ∧
          selfOk (renN (renDom o) (nameS di.name)) (renX (renDom o) sx) 0 = true :=
  emitXs_loop_selfOk h (fun _ _ _ _ _ hpd => parserEarlier hpd)

end Bridge.Close
