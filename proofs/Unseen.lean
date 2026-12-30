-- SPDX-License-Identifier: GPL-2.0-only
import Quiet
/-! # The library's writes into free clusters are of the kind that nobody sees (`Idle`), and where orders can stop: in one of the groups between two flushes. -/
namespace Files
open Fat
theorem Idle.append {D V l} {g h : Writes} (a : ∀ w ∈ g, Idle D V l w) (b : ∀ w ∈ h, Idle D V l w) : ∀ w ∈ g ++ h, Idle D V l w := fun w m => (List.mem_append.1 m).elim (a w) (b w)
section
variable {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V) {l : List Nat} (hl : ∀ c ∈ l, ok V c)
include F hl
omit hl in
/-- a cluster lies behind the table -/
theorem Fits.behind (c : Nat) : V.table + le (D 0) 16 1 * le (D 0) 36 4 ≤ first V c := by have := F.data; unfold first; omega
omit hl in
/-- two clusters have no sector in common -/
theorem Fits.apart {c d s : Nat} (hc : ok V c) (hd : ok V d) (h1 : first V c ≤ s) (h2 : s < first V c + V.per) (h3 : first V d ≤ s) (h4 : s < first V d + V.per) : c = d := by
  have hc := hc.1; have hd := hd.1; unfold first at *
  have key : ∀ x y : Nat, x < y → x * V.per + V.per ≤ y * V.per := fun x y h => by have := Nat.mul_le_mul_right V.per h; rw [Nat.succ_mul] at this; exact this
  rcases Nat.lt_trichotomy (c - 2) (d - 2) with q | q | q
  · have := key _ _ q; omega
  · omega
  · have := key _ _ q; omega
/-- contents of clusters that are not in use -/
theorem content_idle {cs : List Nat} (h : ∀ c ∈ cs, ok V c ∧ c ∉ l) (data : List UInt8) : ∀ w ∈ content V cs data, Idle D V l w := by
  intro w m; have g := content_good F (fun c m => (h c m).1) data w m; obtain ⟨s, b⟩ := w; unfold content at m
  have m1 := (List.of_mem_zip m).1
  simp only [List.mem_flatMap, List.mem_range'_1] at m1; obtain ⟨c, c1, c2, c3⟩ := m1
  refine ⟨Nat.ne_of_gt g.1, fun d k e => ?_, fun d k q => ?_⟩
  · have a := F.behind c; have t := F.top; have := (hl d k).2; dsimp only at e
    rcases Nat.eq_zero_or_pos (le (D 0) 16 1) with z | z
    · exact absurd z F.copies
    · have := Nat.mul_le_mul_right (le (D 0) 36 4) z; omega
  · exact (h c c1).2 (F.apart (h c c1).1 (hl d k) c2 c3 q.1 q.2 ▸ k)
/-- new numbers for clusters that are not in use. `E`: maybe some writes later, with the same numbers -/
theorem table_idle {E : Disk} (h0 : E 0 = D 0) (hE : Full E) (he : ∀ c ∈ l, Fat.after E V c = Fat.after D V c) {new : List (Nat × Nat)} (k : ∀ x ∈ new, x.1 < V.top ∧ x.1 ∉ l) : ∀ w ∈ table E V new, Idle D V l w := by
  intro w m; have g := table_good F hE h0 (fun x m => (k x m).1) w m; unfold table at m; dsimp only at m; rw [h0] at m
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter, List.any_eq_true, beq_iff_eq] at m
  obtain ⟨i, i1, y, ⟨t, ⟨-, x, x1, x2⟩, rfl⟩, rfl⟩ := m
  have a := (k x x1).1; have b := F.top
  have t1 : t < le (D 0) 36 4 := by omega
  have t2 : (i + 1) * le (D 0) 36 4 ≤ le (D 0) 16 1 * le (D 0) 36 4 := Nat.mul_le_mul_right _ i1
  rw [Nat.add_mul, Nat.one_mul] at t2
  refine ⟨Nat.ne_of_gt g.1, fun d q e => ?_, fun d q r => ?_⟩
  · dsimp only at e ⊢; have d1 := (hl d q).2
    have i0 : i = 0 := by
      rcases Nat.eq_zero_or_pos i with z | z
      · exact z
      · have := Nat.mul_le_mul_right (le (D 0) 36 4) z; omega
    subst i0
    have td : t = d / 128 := by omega
    subst td
    rw [fold_keep _ _ d (hE _) fun y m => ?_]
    · exact he d q
    · simp only [List.mem_filter, beq_iff_eq] at m; intro z
      have : y.1 = d := by omega
      exact (k y m.1).2 (this ▸ q)
  · have := F.behind d; have := r.1; dsimp only at this; omega
theorem unknown_idle : ∀ w ∈ unknown D V, Idle D V l w := by
  intro w m; have g := unknown_good F w m; unfold unknown at m; dsimp only at m; split at m
  · rename_i h; simp only [List.mem_singleton] at m; subst m; dsimp only at g ⊢
    exact ⟨Nat.ne_of_gt g.1, fun d _ e => absurd e (by dsimp only; omega), fun d _ r => by have := F.behind d; have := r.1; dsimp only at this; omega⟩
  · simp at m
end
theorem links_fst : ∀ (cs : List Nat), ∀ x ∈ links cs, x.1 ∈ cs
  | [], x, m => by simp [links] at m
  | [c], x, m => by simp [links] at m; subst m; simp
  | c :: d :: t, x, m => by
    rw [links, List.mem_cons] at m
    rcases m with rfl | m
    · simp
    · exact List.mem_cons_of_mem _ (links_fst (d :: t) x m)
/-- the clusters that `spare` gives are free, so not in use -/
theorem spare_free {D : Disk} {V : Vol} {k c : Nat} (h : c ∈ spare D V k) : Fat.after D V c = 0 := by
  have := List.mem_of_mem_take h; simp only [List.mem_filter, decide_eq_true_eq] at this; exact this.2
theorem spare_single (D : Disk) (V : Vol) (k : Nat) : (spare D V k).Nodup := ((List.nodup_range' ..).filter _).sublist (List.take_sublist _ _)
/-! ## Where the orders can stop -/
/-- some writes of a group are on the disk, others not -/
def Part (D : Disk) (g : Writes) (D' : Disk) : Prop := ∀ i, D' i = D i ∨ (i, D' i) ∈ g
theorem carry_part (D : Disk) (g : Writes) : Part D g (carry D g) := by
  have key : ∀ (g : Writes) (E : Disk), Part E g (done E (g.map fun (s, b) => .write s b)) := by
    intro g; induction g with
    | nil => intro E i; exact .inl rfl
    | cons w g ih =>
      intro E i; obtain ⟨s, b⟩ := w; simp only [List.map_cons, done]
      rcases ih (set E s b) i with q | q
      · rw [q]; unfold set; split
        · rename_i e; subst e; exact .inr (by simp)
        · exact .inl rfl
      · exact .inr (by simp [q])
  exact key g D
/-- the states between which orders can stop: a part of the first group; or all of it, and so on -/
def Halts : Disk → List Writes → Disk → Prop
  | D, [], D' => D' = D
  | D, g :: gs, D' => Part D g D' ∨ Halts (carry D g) gs D'
theorem Halts.now : ∀ (gs : List Writes) (D : Disk), Halts D gs D
  | [], _ => rfl
  | _ :: _, _ => .inl fun _ => .inl rfl
theorem done_append (a b : List Order) : ∀ D, done D (a ++ b) = done (done D a) b := by
  induction a with
  | nil => intro D; rfl
  | cons o a ih => intro D; cases o <;> simp [done, ih]
theorem stop_group (g : Writes) (rest : List Order) {D D' : Disk} (h : Stop D (g.map (fun (s, b) => .write s b) ++ .flush :: rest) D') : Part D g D' ∨ Stop (carry D g) rest D' := by
  have nf : Order.flush ∉ g.map (fun (s, b) => Order.write s b) := by simp
  generalize e : g.map (fun (s, b) => Order.write s b) ++ .flush :: rest = os at h
  have split : ∀ (a b : List Order) x y, Order.flush ∉ a → Order.flush ∉ b → a ++ .flush :: x = b ++ .flush :: y → a = b ∧ x = y := by
    intro a; induction a with
    | nil => intro b x y _ hb e; cases b with
      | nil => simpa using e
      | cons o b => simp at e hb; exact absurd e.1 hb.1
    | cons o a ih => intro b x y ha hb e; cases b with
      | nil => simp at e ha; exact absurd e.1.symm ha.1
      | cons o' b => simp at e ha hb; obtain ⟨h1, h2⟩ := ih b x y ha.2 hb.2 e.2; exact ⟨by rw [e.1, h1], h2⟩
  have front : ∀ (a ws : List Order) x r, Order.flush ∉ ws → a ++ .flush :: x = ws ++ r → ws ⊆ a := by
    intro a; induction a with
    | nil => intro ws x r hw e; cases ws with
      | nil => simp
      | cons o ws => simp at e hw; exact absurd e.1 hw.1
    | cons o a ih => intro ws x r hw e; cases ws with
      | nil => simp
      | cons o' ws => simp at e hw; intro z m; rcases List.mem_cons.1 m with rfl | m
                      · simp [e.1]
                      · exact List.mem_cons_of_mem _ (ih ws x r hw.2 e.2 m)
  cases h with
  | now => exact .inl fun i => .inl rfl
  | some _ ws r _ h hw =>
    refine .inl fun i => (h i).imp_right fun m => ?_
    have := front _ _ _ _ hw e m; simp only [List.mem_map] at this; obtain ⟨w, w1, w2⟩ := this
    injection w2 with a b; obtain ⟨w', w''⟩ := w; dsimp only at a b; subst a; rw [← b]; exact w1
  | later _ ws r _ hw h => obtain ⟨rfl, rfl⟩ := split _ _ _ _ nf hw e; exact .inr h
/-- **Orders stop in one of their groups**: a part of its writes is there, and all of the groups before it. -/
theorem stop_orders : ∀ (gs : List Writes) (D D' : Disk), Stop D (orders gs) D' → Halts D gs D' := by
  intro gs; induction gs with
  | nil => intro D D' h
           generalize e : orders [] = os at h; have e : os = [] := by rw [← e]; rfl
           cases h with
           | now => rfl
           | some _ ws r _ h _ => simp at e; obtain ⟨rfl, rfl⟩ := e; exact funext fun i => (h i).resolve_right (by simp)
           | later _ ws r => simp at e
  | cons g gs ih =>
    intro D D' h
    by_cases q : g = []
    · subst q; exact .inr (ih _ _ h)
    · have : orders (g :: gs) = g.map (fun (s, b) => .write s b) ++ .flush :: orders gs := by unfold orders; rw [List.filter_cons_of_pos (by simpa using q)]; simp
      rw [this] at h; exact (stop_group g _ h).imp_right (ih _ _)
end Files
