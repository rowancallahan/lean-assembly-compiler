-- SPDX-License-Identifier: GPL-2.0-only
import ProgramDir
import Listing
import Picture
/-! # nano/dir.lean gives the entries of a directory, on every disk, also a damaged one -/
namespace Dir
open Fat
section
variable (x : List UInt8) (hx : x.length < 2 ^ 42)
include hx
theorem head {p : UInt64} {d : UInt8} {a : List UInt8} (h : At x p.toNat (d :: a)) : rd x p = d.toUInt64 ∧ (p + 1).toNat = p.toNat + 1 ∧ At x (p + 1).toNat a := by
  have b := h.1; simp only [List.length_cons] at b
  have e : (p + 1).toNat = p.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
  have r := h.byte hx 0 (by simp); rw [UInt64.add_zero] at r
  have t := h.sub 1 a.length (by simp; omega)
  rw [List.drop_succ_cons, List.drop_zero, List.take_length] at t
  exact ⟨r, e, by rw [e]; exact t⟩
theorem ent_eq (n : Nat) : ∀ (p : UInt64) (e o : List UInt8), e.length = n → At x p.toNat e → ent n x p o = o ++ e := by
  induction n with
  | zero => intro p e o h _; have : e = [] := List.eq_nil_of_length_eq_zero h
            subst this; simp [ent]
  | succ n ih =>
    intro p e o h ha
    cases e with
    | nil => simp at h
    | cons b e => obtain ⟨h1, _, h3⟩ := head x hx ha; rw [ent, h1, ih _ e _ (by simpa using h) h3]; simp [put]
end
/-! ## The entries of a sector, and of sectors -/
def live (e : List UInt8) : Bool := e.getD 0 0 != 0
def cut (l : List UInt8) (n : Nat) : List (List UInt8) := (List.range n).map fun i => (l.drop (32 * i)).take 32
theorem cut_succ (l : List UInt8) (n : Nat) : cut l (n + 1) = l.take 32 :: cut (l.drop 32) n := by
  unfold cut; rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]; congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp, List.drop_drop]; congr 2; omega
section
variable (x : List UInt8) (hx : x.length < 2 ^ 42)
include hx
theorem ens_eq (n : Nat) : ∀ (p : UInt64) (l o : List UInt8), l.length = 32 * n → At x p.toNat l →
    ens n x p o = o ++ ((cut l n).takeWhile live).flatten ∧ (zer n x p == 1) = !(cut l n).all live := by
  induction n with
  | zero => intro p l o _ _; simp [ens, zer, cut]
  | succ n ih =>
    intro p l o h1 h2
    have b := h2.1
    have e32 : (l.take 32).length = 32 := by simp; omega
    have a0 : At x p.toNat (l.take 32) := by have := h2.sub 0 32 (by omega); simpa using this
    have aT := h2.sub 32 (32 * n) (by omega)
    rw [List.take_of_length_le (by simp; omega)] at aT
    have p32 : (p + 32).toNat = p.toNat + 32 := by rw [ad _ _ (by simp; omega)]; rfl
    have next := fun o => ih (p + 32) (l.drop 32) o (by simp; omega) (by rw [p32]; exact aT)
    have r0 := a0.byte hx 0 (by rw [e32]; decide); rw [UInt64.add_zero] at r0
    simp only [UInt64.reduceToNat] at r0
    have q : (rd x p == 0) = !live (l.take 32) := by
      rw [r0, live, Bool.eq_iff_iff, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, u8c, Bool.not_eq_true', bne_eq_false_iff_eq]
    rw [cut_succ, ens, zer, q, ent_eq x hx 32 p _ o e32 a0]
    cases k : live (l.take 32) with
    | false => simp [k]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false, List.takeWhile_cons, k, if_true, List.all_cons, Bool.true_and, (next _).1, (next []).2, and_true]
      simp
end
theorem while_append {A : Type} (p : A → Bool) (a b : List A) : (a ++ b).takeWhile p = if a.all p then a ++ b.takeWhile p else a.takeWhile p := by
  induction a with
  | nil => simp
  | cons c a ih => cases h : p c <;> simp [h, ih]; split <;> rfl
theorem while_all {A : Type} (p : A → Bool) (a : List A) : (a.takeWhile p).length < a.length ↔ a.all p = false := by
  induction a with
  | nil => simp
  | cons c a ih => cases h : p c <;> simp [h]; simpa using ih
theorem four (a : UInt64) : (a * 4 + 1) &&& 3 = 1 ∧ (a * 4) &&& 3 = 0 := by
  have m : ∀ c : UInt64, (c &&& 3).toNat = c.toNat % 4 := fun c => by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod c.toNat 2
  constructor <;> (apply UInt64.toNat_inj.1; rw [m]; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega)
theorem zs_low (n : Nat) : ∀ (x : List UInt8) (s e : UInt64), zs n x s e = 2 ∨ zs n x s e = 3 ∨ zs n x s e &&& 3 = 1 := by
  induction n with
  | zero => intro x s e; exact .inr (.inl rfl)
  | succ n ih =>
    intro x s e; rw [zs]; dsimp only
    split
    · split
      · exact .inr (.inr (four s).1)
      · split
        · exact .inl rfl
        · exact ih _ _ _
    · exact .inr (.inl rfl)
/-- walking first without writing changes nothing in what comes out -/
theorem dry_cl (n : Nat) : ∀ (x : List UInt8) (b c : UInt64) (o : List UInt8), (if dry n x b c == 2 then cl n x b c o else if dry n x b c &&& 3 == 1 then p4 x (put [] 1) (dry n x b c >>> 2) else put [] 0) = cl n x b c o := by
  have z0 : ∀ A B C : List UInt8, (if (0 : UInt64) == 2 then A else if (0 : UInt64) &&& 3 == 1 then B else C) = C := fun A B C => by rw [if_neg (by decide), if_neg (by decide)]
  have d1 : ∀ r : UInt64, r &&& 3 = 1 → (r == 2) = false ∧ (r == 3) = false ∧ (r &&& 3 == 1) = true := fun r h => by
    refine ⟨?_, ?_, by simp [h]⟩ <;> (simp only [beq_eq_false_iff_ne]; rintro rfl; revert h; decide)
  induction n with
  | zero => intro x b c o; rw [dry, cl]; exact z0 _ _ _
  | succ n ih =>
    intro x b c o; rw [dry, cl]; dsimp only
    by_cases h1 : c < 2
    · rw [if_pos h1, if_pos h1]; exact z0 _ _ _
    rw [if_neg h1, if_neg h1]
    by_cases h2 : c < lim x b
    case neg => rw [if_neg h2, if_neg h2]; exact z0 _ _ _
    rw [if_pos h2, if_pos h2]
    rcases zs_low 128 x (fst x b c) (fst x b c + spc x b) with r | r | r
    · rw [r]; rfl
    · rw [r]; simp only [show ((3 : UInt64) == 2) = false from rfl, show ((3 : UInt64) == 3) = true from rfl, if_true, if_false, Bool.false_eq_true]
      by_cases k : (nx x b c &&& 3 == 0) = true
      · rw [if_pos k, if_pos k]
        by_cases q : nx x b c >>> 2 < 0x0FFFFFF8
        · rw [if_pos q, if_pos q]; exact ih _ _ _ _
        · rw [if_neg q, if_neg q]; rfl
      · rw [if_neg k, if_neg k]
        have k1 : nx x b c &&& 3 = 1 := by
          unfold nx at k ⊢; dsimp only at k ⊢; split
          · exact (four _).1
          · rename_i z; rw [if_neg z, (four _).2] at k; simp at k
        obtain ⟨a1, _, a3⟩ := d1 _ k1; rw [a1, a3]; rfl
    · obtain ⟨a1, a2, a3⟩ := d1 _ r; rw [a1, a2]; simp only [if_false, Bool.false_eq_true]; rw [a1, a3]; rfl
section
variable (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
  (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (x : List UInt8) (hq : x = ask D path read) (hx : x.length < 2 ^ 42)
include hD hp hl hr hq hx in
theorem zs_eq (total : Nat) (ht : total < 2 ^ 32) (e : UInt64) (he : e.toNat ≤ total) (n : Nat) : ∀ s : UInt64, e.toNat ≤ s.toNat + n →
    let es := (List.range' s.toNat (e.toNat - s.toNat)).flatMap fun s => entries (D s)
    Wants read total (zs n x s e) ∨ ((zs n x s e).toNat = (if es.all live then 3 else 2) ∧ ∀ o, wr n x s e o = o ++ (es.takeWhile live).flatten) := by
  induction n with
  | zero => intro s h; rw [show e.toNat - s.toNat = 0 by omega]; exact .inr ⟨rfl, fun o => by simp [wr]⟩
  | succ n ih =>
    intro s h
    dsimp only; rw [zs]; simp only [wr]
    by_cases c : s.toNat < e.toNat
    · rw [if_pos ((lt' _ _).2 c)]; simp only [if_pos ((lt' _ _).2 c)]
      rcases sec_eq D hD path hp hl read hr x hq hx s with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos (by rw [eq', h1]; rfl)]
        exact .inl ⟨s.toNat, by rw [ad _ _ (by rw [mu _ _ (by simp; omega)]; simp; omega), mu _ _ (by simp; omega)]; simp; omega, h2, by omega⟩
      · rw [if_neg (by rw [eq']; simp; omega), show e.toNat - s.toNat = (e.toNat - (s.toNat + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
        have k := fun o => ens_eq x hx 16 (sec x s) (D s.toNat) o (hD _) h2
        have s1 : (s + 1).toNat = s.toNat + 1 := by rw [ad _ _ (by simp; omega)]; rfl
        have next := ih (s + 1) (by omega); rw [s1] at next
        have ce : cut (D s.toNat) 16 = entries (D s.toNat) := rfl
        rw [ce] at k
        rw [(k []).2, while_append, List.all_append]; simp only [(k _).1]
        cases q : (entries (D s.toNat)).all live with
        | false => exact .inr ⟨by simp, fun o => by simp⟩
        | true =>
          have tw : (entries (D s.toNat)).takeWhile live = entries (D s.toNat) := by
            have := while_all live (entries (D s.toNat)); rw [q] at this
            have l := (List.takeWhile_prefix (l := entries (D s.toNat)) live)
            exact l.eq_of_length_le (by simpa using this)
          simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, Bool.true_and, tw]
          rcases next with w | ⟨w1, w2⟩
          · exact .inl w
          · exact .inr ⟨w1, fun o => by rw [w2, List.flatten_append, List.append_assoc]⟩
    · rw [if_neg (fun k => c ((lt' _ _).1 k)), show e.toNat - s.toNat = 0 by omega]; simp only [if_neg (fun k => c ((lt' _ _).1 k))]
      exact .inr ⟨rfl, fun o => by simp⟩
variable (b : UInt64) (hb : At x b.toNat (D 0)) (V : Vol) (hV : vol (D 0) = some V)
include hD hp hl hr hq hx hb hV in
theorem di_eq (n : Nat) : ∀ (names : List (List UInt8)) (q c : UInt64), names.length < n → (∀ a ∈ names, a.length = 11) → At x q.toNat names.flatten → q.toNat + 11 * names.length = (hd x).toNat → c.toNat < 2 ^ 33 →
    Wants read (total D) (di n x b q c) ∨ match into D V names c.toNat with | none => (di n x b q c).toNat = 0 | some k => (di n x b q c).toNat = 4 * k + 2 := by
  induction n with
  | zero => intro names q c h2; omega
  | succ n ih =>
    intro names q c h2 h3 h4 h5 h6
    match names with
    | [] =>
      rw [di, if_pos (by rw [eq', ← h5]; simp), into]; refine .inr ?_; dsimp only
      rw [ad _ _ (by rw [mu _ _ (by simp; omega)]; simp; omega), mu _ _ (by simp; omega)]; simp; omega
    | name :: t =>
      have hn := h3 name (by simp)
      have ft := Fat.flat_len t fun a h => h3 a (by simp [h])
      have a1 : At x q.toNat name := by have := h4.sub 0 11 (by simp [hn]); rw [List.flatten_cons, List.drop_zero, List.take_left' hn] at this; exact this
      have a2 : At x (q.toNat + 11) t.flatten := by have := h4.sub 11 (11 * t.length) (by simp [hn, ft]); rw [List.flatten_cons, List.drop_left' hn, List.take_of_length_le (by omega)] at this; exact this
      have b1 := a1.1
      have q11 : (q + 11).toNat = q.toNat + 11 := by rw [ad _ _ (by simp; omega)]; rfl
      simp only [List.length_cons] at h2 h5
      rw [di, if_neg (by rw [eq', ← h5]; simp), into]; dsimp only
      rcases dr_eq D hD path hp hl read hr x hq hx b hb V hV name hn q a1 4096 c with ⟨s, w1, w2⟩ | w
      · rw [if_neg (by rw [eq', and3, w1]; simp)]; exact .inl ⟨s, w1, w2⟩
      · cases hF : find D V name 4096 c.toNat with
        | none => rw [hF] at w; have w : _ = 0 := w; rw [if_neg (by rw [eq', and3, w]; simp)]; exact .inr w
        | some e =>
          rw [hF] at w
          obtain ⟨e1, e2, e3, -⟩ := entry_eq x hx _ e w
          rw [if_pos e1, e2, Option.bind_some]
          by_cases hdir : isDir e
          · simp only [hdir, not_true, decide_false, Bool.false_eq_true, if_false, if_true]
            have cb : cluster e < 2 ^ 33 := by have := le_lt e 2 26; have := le_lt e 2 20; unfold cluster; omega
            have := ih t (q + 11) (clu x (dr 4096 x b q c >>> 2)) (by omega) (fun a h => h3 a (by simp [h])) (by rw [q11]; exact a2) (by rw [q11, ← h5]; omega) (by rw [e3]; exact cb)
            rwa [e3] at this
          · simp only [hdir, not_false_eq_true, decide_true, if_true, if_false]; exact .inr rfl
include hD hp hl hr hq hx hb hV in
theorem cl_eq (n : Nat) : ∀ (c : UInt64) (o : List UInt8), (∃ s, cl n x b c o = 1 :: be4 s ∧ s ∉ read ∧ s < total D) ∨
    match all D V n c.toNat with | none => cl n x b c o = [0] | some es => cl n x b c o = o ++ es.flatten := by
  obtain ⟨h1, -, -, htop, -, h0, h0', h5, h6, -, h7⟩ := disk D hD x hx b hb V hV
  induction n with
  | zero => intro c o; exact .inr rfl
  | succ n ih =>
    intro c o
    rw [cl, all]; dsimp only
    rw [two_if _ V c _ htop]
    by_cases k : ok V c.toNat
    · rw [if_pos k, if_pos k]
      have f := fst_eq D hD x hx b hb V hV c k
      have g := (h7 _ k).1
      have e : (fst x b c + spc x b).toNat = first V c.toNat + V.per := by rw [ad _ _ (by rw [f, h1]; omega), f, h1]
      have := zs_eq D hD path hp hl read hr x hq hx (total D) h6 (fst x b c + spc x b) (by rw [e]; exact g) 128 (fst x b c) (by rw [e, f]; omega)
      rw [e, f, Nat.add_sub_cancel_left] at this; dsimp only at this
      rw [show (List.range' (first V c.toNat) V.per).flatMap (fun s => entries (D s)) = clusterEntries D V c.toNat from rfl] at this
      have wa := while_all live (clusterEntries D V c.toNat)
      simp only [show (fun e : List UInt8 => e.getD 0 0 != 0) = live from rfl, wa]
      rcases this with ⟨s, w1, w2⟩ | ⟨w1, w2⟩
      · rw [if_neg (by rw [eq', w1]; simp; omega), if_neg (by rw [eq', w1]; simp; omega)]
        exact .inl ⟨s, by rw [p4_eq x _ _ s (by rw [shr2, w1]; omega)]; rfl, w2⟩
      · simp only [w2]
        cases q : (clusterEntries D V c.toNat).all live with
        | false => rw [q] at w1; rw [if_pos (by rw [eq', w1]; rfl), if_pos (.inl rfl)]; exact .inr rfl
        | true =>
          rw [q] at w1; rw [if_neg (by rw [eq', w1]; decide), if_pos (by rw [eq', w1]; rfl)]
          rcases nx_eq D hD path hp hl read hr x hq hx b hb V hV c k with ⟨s, v1, v2⟩ | v1
          · rw [if_neg (by rw [eq', and3, v1]; simp)]
            exact .inl ⟨s, by rw [p4_eq x _ _ s (by rw [shr2, v1]; omega)]; rfl, v2⟩
          · have s2 : (nx x b c >>> 2).toNat = after D V c.toNat := by rw [shr2, v1]; omega
            rw [if_pos (by rw [eq', and3, v1]; simp)]
            by_cases z : 0x0FFFFFF8 ≤ after D V c.toNat
            · rw [if_neg (by rw [lt', s2]; simp; omega), if_pos (.inr z)]; exact .inr rfl
            · rw [if_pos (by rw [lt', s2]; simp; omega), if_neg (by simpa using z)]
              have := ih (nx x b c >>> 2) (o ++ ((clusterEntries D V c.toNat).takeWhile live).flatten); rw [s2] at this
              rcases this with t | t
              · exact .inl t
              · refine .inr ?_
                cases hA : all D V n (after D V c.toNat) with
                | none => rw [hA] at t; exact t
                | some es => rw [hA] at t; dsimp only [Option.map_some]; rw [List.flatten_append, ← List.append_assoc]; exact t
    · rw [if_neg k, if_neg k]; exact .inr rfl
end
/-- One start of the program with sectors of the disk `D`: it wants a sector that it does not have and that lies on the disk, or it gives the entries. -/
theorem step_eq (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
    (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (hx : (ask D path read).length < 2 ^ 42) :
    (∃ s, m (ask D path read) = 1 :: be4 s ∧ s ∉ read ∧ (s = 0 ∨ s < total D)) ∨ match inside D path with | none => m (ask D path read) = [0] | some es => m (ask D path read) = 2 :: es.flatten := by
  generalize hq : ask D path read = x at *
  have hq := hq.symm
  obtain ⟨d1, -, d3⟩ := hd_eq D path hp hl read x hq
  rw [m, inside]; dsimp only; rw [dry_cl]
  rcases sec_eq D hD path hp hl read hr x hq hx 0 with ⟨h1, h2⟩ | ⟨h1, hb⟩
  · rw [if_pos (by rw [eq', h1]; rfl)]; exact .inl ⟨0, by rw [p4_eq x _ _ 0 rfl]; rfl, h2, .inl rfl⟩
  · rw [if_neg (by rw [eq']; simp; omega), good_eq D hD x hx _ hb]
    simp only [UInt64.reduceToNat] at hb
    cases hV : vol (D 0) with
    | none => exact .inr rfl
    | some V =>
      rw [if_neg (by simp), Option.bind_some]
      obtain ⟨-, -, -, -, g5, -⟩ := disk D hD x hx _ hb V hV
      have fl := Fat.flat_len path hp
      have a1 : At x (1 : UInt64).toNat path.flatten := by
        refine ⟨?_, by rw [show (1 : UInt64).toNat = 1 from rfl, d3, List.take_left' rfl]⟩
        have := congrArg List.length d3; simp only [List.length_drop, List.length_append] at this
        have : 0 < x.length := by rw [hq, ask]; simp
        simp only [UInt64.reduceToNat]; omega
      have rb : V.root < 2 ^ 32 := by rw [(vol_some _ V hV).1]; exact le_lt _ 4 44
      have := di_eq D hD path hp hl read hr x hq hx _ hb V hV 256 path 1 (l4 x (sec x 0 + 44)) hl hp a1 (by rw [d1]; rfl) (by rw [g5]; omega)
      rw [g5] at this
      generalize di 256 x (sec x 0) 1 (l4 x (sec x 0 + 44)) = r at *
      rcases this with ⟨s, w1, w2, w3⟩ | w
      · rw [if_neg (by rw [eq', and3, w1]; simp), if_pos (by rw [eq', and3, w1]; simp)]
        exact .inl ⟨s, by rw [p4_eq x _ _ s (by rw [shr2, w1]; omega)]; rfl, w2, .inr w3⟩
      · cases hI : into D V path V.root with
        | none => rw [hI] at w; dsimp only at w; rw [if_neg (by rw [eq', and3, w]; simp), if_neg (by rw [eq', and3, w]; simp)]; exact .inr rfl
        | some c =>
          rw [hI] at w; dsimp only at w
          rw [if_pos (by rw [eq', and3, w]; simp), Option.bind_some]
          have := cl_eq D hD path hp hl read hr x hq hx _ hb V hV 4096 (r >>> 2) (put [] 2)
          rw [show (r >>> 2).toNat = c by rw [shr2, w]; omega] at this
          rcases this with ⟨s, w1, w2, w3⟩ | t
          · exact .inl ⟨s, w1, w2, .inr w3⟩
          · refine .inr ?_
            cases hA : all D V 4096 c with
            | none => rw [hA] at t; exact t
            | some es => rw [hA] at t; dsimp only; rw [t]; rfl
/-- What start/find.h does: start the program, read the sector it wants, start it again, at most `n` times. `none`: not finished. -/
def around (D : Nat → List UInt8) (path : List (List UInt8)) : Nat → List Nat → Option (Option (List UInt8))
  | 0, _ => none
  | n + 1, sofar => match m (ask D path sofar) with
    | [1, a, b, c, d] => around D path n (sofar ++ [nr a b c d])
    | 2 :: t => some (some t)
    | _ => some none
/-- **`dir`, started again with each sector it wants, gives the entries of the directory, `inside`, or says that there is none:** for every disk, also a damaged one, and every path, after at most as many starts as the disk has sectors, and two. -/
theorem dir_shows (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256) :
    around D path (total D + 2) [] = some ((inside D path).map List.flatten) := by
  have ht : total D < 2 ^ 32 := le_lt _ 4 _
  have go : ∀ (n : Nat) (read : List Nat), read.Nodup → (∀ s ∈ read, s < total D + 1) → total D + 2 ≤ n + read.length → around D path n read = some ((inside D path).map List.flatten) := by
    intro n
    induction n with
    | zero => intro read h1 h2 h3; have := below _ read h1 h2; omega
    | succ n ih =>
      intro read h1 h2 h3
      have len := below _ read h1 h2
      have h32 : ∀ s ∈ read, s < 2 ^ 32 := fun s h => by have := h2 s h; omega
      have hx : (ask D path read).length < 2 ^ 42 := by
        have : ∀ l : List Nat, (l.flatMap fun s => be4 s ++ D s).length = 516 * l.length := by
          intro l; induction l with
          | nil => rfl
          | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, hD]; simp [be4]; omega
        rw [ask, List.length_cons, List.length_append, this, Fat.flat_len path hp]; omega
      rw [around]
      rcases step_eq D hD path hp hl read h32 hx with ⟨s, w1, w2, w3⟩ | w
      · obtain ⟨a, b, c, d, e, f⟩ := be4_nr s (by omega)
        rw [w1, e]; refine Eq.trans (b := around D path n (read ++ [nr a b c d])) rfl ?_; rw [f]
        refine ih _ ((List.perm_append_singleton s read).nodup_iff.2 (List.nodup_cons.2 ⟨w2, h1⟩)) ?_ (by simp; omega)
        intro t h; rw [List.mem_append, List.mem_singleton] at h; rcases h with h | rfl
        · exact h2 t h
        · omega
      · cases hL : inside D path with
        | none => rw [hL] at w; dsimp only at w; rw [w]; rfl
        | some t => rw [hL] at w; dsimp only at w; rw [w]; rfl
  exact go _ [] List.nodup_nil (by simp) (by simp)
/-! ## Nothing is missing -/
theorem pick_live (name : List UInt8) (l : List (List UInt8)) : pick name l = pick name (l.takeWhile live) ∨ (pick name l = .stop ∧ pick name (l.takeWhile live) = .on) := by
  induction l with
  | nil => exact .inl rfl
  | cons e t ih =>
    by_cases h : e.getD 0 0 = 0
    · refine .inr ⟨by rw [pick, if_pos h], ?_⟩; rw [List.takeWhile_cons, if_neg (by simpa [live] using h)]; rfl
    · rw [List.takeWhile_cons, if_pos (by simpa [live] using h), pick, pick, if_neg h, if_neg h]
      split
      · exact .inl rfl
      · exact ih
theorem pick_mem (name : List UInt8) (l : List (List UInt8)) (e : List UInt8) (h : pick name l = .here e) : e ∈ l ∧ listed e = true ∧ e.take 11 = name := by
  induction l with
  | nil => simp [pick] at h
  | cons a t ih =>
    rw [pick] at h; split at h
    · simp at h
    · split at h
      · rename_i q; cases h; exact ⟨by simp, by simpa [listed] using ⟨q.1, q.2.1⟩, q.2.2⟩
      · obtain ⟨h1, h2⟩ := ih h; exact ⟨by simp [h1], h2⟩
/-- **Nothing that can be opened is missing:** if a name is found in a directory, by the specification of `fat`, then its entry is among those that `ls` lists. (`ht` holds for every disk: `vol_some`.) -/
theorem found_listed (D : Nat → List UInt8) (V : Vol) (ht : V.top ≤ 0x0FFFFFF7) (name e : List UInt8) (n : Nat) : ∀ (c : Nat) (es : List (List UInt8)), find D V name n c = some e → all D V n c = some es → e ∈ es.filter listed ∧ e.take 11 = name := by
  induction n with
  | zero => intro c es h; simp [find] at h
  | succ n ih =>
    intro c es h1 h2
    rw [find] at h1; rw [all] at h2; dsimp only at h2
    split at h1
    · rename_i k; rw [if_pos k] at h2
      simp only [show (fun e : List UInt8 => e.getD 0 0 != 0) = live from rfl] at h2
      rw [show (List.range' (first V c) V.per).flatMap (fun s => entries (D s)) = clusterEntries D V c from rfl] at h1
      rcases pick_live name (clusterEntries D V c) with p | ⟨p, _⟩
      · rw [p] at h1
        cases hF : pick name ((clusterEntries D V c).takeWhile live) with
        | here a =>
          rw [hF] at h1; cases h1; obtain ⟨m1, m2, m3⟩ := pick_mem _ _ _ hF
          split at h2
          · cases h2; exact ⟨List.mem_filter.2 ⟨m1, m2⟩, m3⟩
          · obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.1 h2; exact ⟨List.mem_filter.2 ⟨by simp [m1], m2⟩, m3⟩
        | stop => rw [hF] at h1; simp at h1
        | on =>
          rw [hF] at h1; split at h2
          · rename_i q; exfalso; rcases q with q | q
            · -- the end of the directory is in this cluster: `pick` stops there
              have : pick name (clusterEntries D V c) = .stop := by
                have go : ∀ l : List (List UInt8), (l.takeWhile live).length < l.length → pick name (l.takeWhile live) = .on → pick name l = .stop := by
                  intro l; induction l with
                  | nil => simp
                  | cons a t ih =>
                    intro g1 g2; by_cases h : a.getD 0 0 = 0
                    · rw [pick, if_pos h]
                    · rw [List.takeWhile_cons, if_pos (by simpa [live] using h)] at g1 g2
                      rw [pick, if_neg h] at g2 ⊢; split at g2
                      · simp at g2
                      · rename_i z; rw [if_neg z]; exact ih (by simpa using g1) g2
                exact go _ q hF
              rw [p, hF] at this; simp at this
            · cases n with
              | zero => simp [find] at h1
              | succ n => simp only [find] at h1; split at h1
                          · rename_i o; have := o.2; omega
                          · simp at h1
          · obtain ⟨r, g, rfl⟩ := Option.map_eq_some_iff.1 h2
            obtain ⟨m1, m2⟩ := ih _ r h1 g; exact ⟨by rw [List.filter_append]; exact List.mem_append_right _ m1, m2⟩
      · rw [p] at h1; simp at h1
    · simp at h1
end Dir
