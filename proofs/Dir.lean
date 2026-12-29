-- SPDX-License-Identifier: GPL-2.0-only
import ProgramDir
import Listing
import Picture
/-! # nano/dir.lean gives a directory as `listing` says, on every disk, also a damaged one -/
namespace Dir
open Fat
/-! ## A line -/
theorem nib : ∀ b : UInt8, (hexd (b.toUInt64 >>> 4)).toUInt8 = hex (b.toNat / 16) ∧ (hexd (b.toUInt64 &&& 15)).toUInt8 = hex (b.toNat % 16) := allBytes (by decide +kernel)
theorem self : ∀ b : UInt8, (decide (32 < b.toUInt64) && decide (b.toUInt64 < 127) && (b.toUInt64 != 46) && (b.toUInt64 != 47) && (b.toUInt64 != 92)) = decide (32 < b ∧ b < 127 ∧ b ≠ 46 ∧ b ≠ 47 ∧ b ≠ 92) := allBytes (by decide +kernel)
theorem chr_eq (x : List UInt8) (b : UInt8) (o : List UInt8) : chr x b.toUInt64 o = o ++ byteText b := by
  unfold chr byteText; rw [self]; simp only [decide_eq_true_eq]
  split
  · simp [put]
  · simp only [put, (nib b).1, (nib b).2]; simp [show txt "\\x" = [92, 120] by decide]
theorem trim_nil : trim [] = [] := rfl
theorem trim_cons (d : UInt8) (a : List UInt8) : trim (d :: a) = if trim a = [] ∧ d = 32 then [] else d :: trim a := by
  unfold trim; rw [List.reverse_cons, List.dropWhile_append]
  by_cases h : a.reverse.dropWhile (· == 32) = []
  · by_cases q : d = 32 <;> simp [h, q]
  · simp [h]
theorem trim_pre (a : List UInt8) : trim a = a.take (trim a).length ∧ (trim a).length ≤ a.length := by
  induction a with
  | nil => simp [trim_nil]
  | cons d a ih =>
    rw [trim_cons]; split
    · simp
    · simp only [List.length_cons, List.take_succ_cons]; exact ⟨by rw [← ih.1], by omega⟩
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
theorem nam_eq (a : List UInt8) : ∀ (n : Nat) (i e : UInt64) (o : List UInt8), At x i.toNat a → e.toNat = i.toNat + a.length → a.length ≤ n → nam n x i e o = o ++ a.flatMap byteText := by
  induction a with
  | nil => intro n i e o _ h _; have : ¬ i < e := by rw [lt', h]; simp
           cases n <;> simp [nam, this]
  | cons d a ih =>
    intro n i e o h he hn
    obtain ⟨h1, h2, h3⟩ := head x hx h
    simp only [List.length_cons] at he hn
    cases n with
    | zero => omega
    | succ n => rw [nam, if_pos (by rw [lt']; omega), h1, chr_eq, ih n _ e _ h3 (by omega) (by omega)]; simp
theorem las_eq (a : List UInt8) : ∀ (n : Nat) (i e t : UInt64), At x i.toNat a → e.toNat = i.toNat + a.length → a.length ≤ n → (las n x i e t).toNat = if trim a = [] then t.toNat else i.toNat + (trim a).length := by
  induction a with
  | nil => intro n i e t _ h _; have : ¬ i < e := by rw [lt', h]; simp
           cases n <;> simp [las, this, trim_nil]
  | cons d a ih =>
    intro n i e t h he hn
    obtain ⟨h1, h2, h3⟩ := head x hx h
    simp only [List.length_cons] at he hn
    cases n with
    | zero => omega
    | succ n =>
      rw [las, if_pos (by rw [lt']; omega), h1, ih n _ e _ h3 (by omega) (by omega), trim_cons]
      have q : (d.toUInt64 == 32) = decide (d = 32) := by rw [Bool.eq_iff_iff, show (32 : UInt64) = (32 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
      rw [q]
      by_cases k : trim a = [] <;> by_cases k2 : d = 32 <;> simp [k, k2, h2] <;> omega
theorem full_eq (p : UInt64) (e o : List UInt8) (he : e.length = 32) (h : At x p.toNat e) : full x p o = o ++ nameText e := by
  have b := h.1; rw [he] at b
  have p8 : (p + 8).toNat = p.toNat + 8 := by rw [ad _ _ (by simp; omega)]; rfl
  have p11 : (p + 11).toNat = p.toNat + 11 := by rw [ad _ _ (by simp; omega)]; rfl
  have a1 : At x p.toNat (e.take 8) := by have := h.sub 0 8 (by omega); simpa using this
  have a2 : At x (p + 8).toNat ((e.drop 8).take 3) := by have := h.sub 8 3 (by omega); rwa [← p8] at this
  have l1 : (e.take 8).length = 8 := by simp; omega
  have l2 : ((e.drop 8).take 3).length = 3 := by simp; omega
  have part : ∀ (q : UInt64) (a : List UInt8), At x q.toNat a → At x q.toNat (trim a) := fun q a k => by
    have := k.sub 0 (trim a).length (by have := (trim_pre a).2; omega)
    rw [List.drop_zero, ← (trim_pre a).1] at this; simpa using this
  have e1 := las_eq x hx _ 8 p (p + 8) p a1 (by rw [l1, p8]) (by omega)
  have e2 := las_eq x hx _ 3 (p + 8) (p + 11) (p + 8) a2 (by rw [l2, p8, p11]) (by omega)
  have t1 := (trim_pre (e.take 8)).2; have t2 := (trim_pre ((e.drop 8).take 3)).2
  unfold full nameText; dsimp only
  rw [nam_eq x hx _ 8 p _ o (part p _ a1) (by rw [e1]; split <;> simp_all) (by omega)]
  by_cases k : trim ((e.drop 8).take 3) = []
  · rw [if_neg (by rw [lt', e2, if_pos k]; omega), if_pos k, List.append_nil]
  · have : 0 < (trim ((e.drop 8).take 3)).length := List.length_pos_iff.2 k
    rw [if_pos (by rw [lt', e2, if_neg k]; omega), if_neg k, nam_eq x hx _ 3 _ _ _ (part _ _ a2) (by rw [e2, if_neg k]) (by omega)]; simp [put]
theorem ent_eq (p : UInt64) (e o : List UInt8) (he : e.length = 32) (h : At x p.toNat e) : ent x p o = o ++ if listed e then lineOf e else [] := by
  have r0 := h.byte hx 0 (by rw [he]; decide); rw [UInt64.add_zero] at r0
  have r11 := h.byte hx 11 (by rw [he]; decide)
  have r28 := h.l4 hx 28 (by rw [he]; decide)
  simp only [UInt64.reduceToNat] at r0 r11 r28
  have q : ((e.getD 0 0).toUInt64 == 0xE5) = decide (e.getD 0 0 = 0xE5) := by rw [Bool.eq_iff_iff, show (0xE5 : UInt64) = (0xE5 : UInt8).toUInt64 from rfl]; simp only [beq_iff_eq, decide_eq_true_eq, u8c]
  unfold ent listed; rw [r0, r11, bit8, bit16, q]
  by_cases c5 : e.getD 0 0 = 0xE5
  · simp only [c5]; simp
  by_cases c8 : e.getD 11 0 &&& 8 = 0
  · by_cases c16 : e.getD 11 0 &&& 16 = 0
    · have nd : ¬ isDir e := fun k => k c16
      rw [if_neg (by simpa using c5), if_pos (by simpa using c8), if_pos (by simpa using c16), if_pos (by simpa using ⟨c5, c8⟩), full_eq x hx p e _ he h, dec20, r28, lineOf, if_neg nd]
      simp [put, show txt " " = [32] by decide]
    · have nd : isDir e := c16
      rw [if_neg (by simpa using c5), if_pos (by simpa using c8), if_neg (by simpa using c16), if_pos (by simpa using ⟨c5, c8⟩), full_eq x hx p e _ he h, lineOf, if_pos nd]
      simp [put, show txt "dir " = [100, 105, 114, 32] by decide, show txt "/" = [47] by decide]
  · rw [if_neg (by simpa using c5), if_neg (by simpa using c8), if_neg (by simpa using fun _ => c8)]; simp
end
/-! ## The entries of a sector, and of sectors -/
def live (e : List UInt8) : Bool := e.getD 0 0 != 0
def cut (l : List UInt8) (n : Nat) : List (List UInt8) := (List.range n).map fun i => (l.drop (32 * i)).take 32
theorem cut_succ (l : List UInt8) (n : Nat) : cut l (n + 1) = l.take 32 :: cut (l.drop 32) n := by
  unfold cut; rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]; congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp, List.drop_drop]; congr 2; omega
theorem text_append (a b : List (List UInt8)) : text (a ++ b) = text a ++ text b := by simp [text]
section
variable (x : List UInt8) (hx : x.length < 2 ^ 42)
include hx
theorem ens_eq (n : Nat) : ∀ (p : UInt64) (l o : List UInt8), l.length = 32 * n → At x p.toNat l →
    ens n x p o = o ++ text ((cut l n).takeWhile live) ∧ (zer n x p == 1) = !(cut l n).all live := by
  induction n with
  | zero => intro p l o _ _; simp [ens, zer, cut, text]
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
    rw [cut_succ, ens, zer, q, ent_eq x hx p _ o e32 a0]
    cases k : live (l.take 32) with
    | false => simp [k, text]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false, List.takeWhile_cons, k, if_true, List.all_cons, Bool.true_and, (next _).1, (next []).2, and_true]
      rw [show l.take 32 :: (cut (l.drop 32) n).takeWhile live = [l.take 32] ++ (cut (l.drop 32) n).takeWhile live from rfl, text_append, ← List.append_assoc]; congr 2
      cases q2 : listed (l.take 32) <;> simp [text, q2]
end
theorem while_append {A : Type} (p : A → Bool) (a b : List A) : (a ++ b).takeWhile p = if a.all p then a ++ b.takeWhile p else a.takeWhile p := by
  induction a with
  | nil => simp
  | cons c a ih => cases h : p c <;> simp [h, ih]; split <;> rfl
theorem while_all {A : Type} (p : A → Bool) (a : List A) : (a.takeWhile p).length < a.length ↔ a.all p = false := by
  induction a with
  | nil => simp
  | cons c a ih => cases h : p c <;> simp [h]; simpa using ih
section
variable (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
  (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (x : List UInt8) (hq : x = ask D path read) (hx : x.length < 2 ^ 42)
include hD hp hl hr hq hx in
theorem zs_eq (total : Nat) (ht : total < 2 ^ 32) (e : UInt64) (he : e.toNat ≤ total) (n : Nat) : ∀ s : UInt64, e.toNat ≤ s.toNat + n →
    let es := (List.range' s.toNat (e.toNat - s.toNat)).flatMap fun s => entries (D s)
    Wants read total (zs n x s e) ∨ ((zs n x s e).toNat = (if es.all live then 3 else 2) ∧ ∀ o, wr n x s e o = o ++ text (es.takeWhile live)) := by
  induction n with
  | zero => intro s h; rw [show e.toNat - s.toNat = 0 by omega]; exact .inr ⟨rfl, fun o => by simp [wr, text]⟩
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
          · exact .inr ⟨w1, fun o => by rw [w2, text_append, List.append_assoc]⟩
    · rw [if_neg (fun k => c ((lt' _ _).1 k)), show e.toNat - s.toNat = 0 by omega]; simp only [if_neg (fun k => c ((lt' _ _).1 k))]
      exact .inr ⟨rfl, fun o => by simp [text]⟩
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
    match all D V n c.toNat with | none => cl n x b c o = [0] | some es => cl n x b c o = o ++ text es := by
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
              have := ih (nx x b c >>> 2) (o ++ text ((clusterEntries D V c.toNat).takeWhile live)); rw [s2] at this
              rcases this with t | t
              · exact .inl t
              · refine .inr ?_
                cases hA : all D V n (after D V c.toNat) with
                | none => rw [hA] at t; exact t
                | some es => rw [hA] at t; dsimp only [Option.map_some]; rw [text_append, ← List.append_assoc]; exact t
    · rw [if_neg k, if_neg k]; exact .inr rfl
end
/-- One start of the program with sectors of the disk `D`: it wants a sector that it does not have and that lies on the disk, or it says what `listing` says. -/
theorem step_eq (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256)
    (read : List Nat) (hr : ∀ s ∈ read, s < 2 ^ 32) (hx : (ask D path read).length < 2 ^ 42) :
    (∃ s, m (ask D path read) = 1 :: be4 s ∧ s ∉ read ∧ (s = 0 ∨ s < total D)) ∨ match listing D path with | none => m (ask D path read) = [0] | some t => m (ask D path read) = 2 :: t := by
  generalize hq : ask D path read = x at *
  have hq := hq.symm
  obtain ⟨d1, -, d3⟩ := hd_eq D path hp hl read x hq
  rw [m, listing]; dsimp only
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
            | some es => rw [hA] at t; dsimp only [Option.map_some]; rw [t]; rfl
/-- What start/find.h does: start the program, read the sector it wants, start it again, at most `n` times. `none`: not finished. -/
def around (D : Nat → List UInt8) (path : List (List UInt8)) : Nat → List Nat → Option (Option Text)
  | 0, _ => none
  | n + 1, sofar => match m (ask D path sofar) with
    | [1, a, b, c, d] => around D path n (sofar ++ [nr a b c d])
    | 2 :: t => some (some t)
    | _ => some none
/-- **`dir`, started again with each sector it wants, gives the directory as `listing` says, or says that there is none:** for every disk, also a damaged one, and every path, after at most as many starts as the disk has sectors, and two. -/
theorem dir_shows (D : Nat → List UInt8) (hD : ∀ s, (D s).length = 512) (path : List (List UInt8)) (hp : ∀ a ∈ path, a.length = 11) (hl : path.length < 256) :
    around D path (total D + 2) [] = some (listing D path) := by
  have ht : total D < 2 ^ 32 := le_lt _ 4 _
  have go : ∀ (n : Nat) (read : List Nat), read.Nodup → (∀ s ∈ read, s < total D + 1) → total D + 2 ≤ n + read.length → around D path n read = some (listing D path) := by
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
      · cases hL : listing D path with
        | none => rw [hL] at w; dsimp only at w; rw [w]; rfl
        | some t => rw [hL] at w; dsimp only at w; rw [w]; rfl
  exact go _ [] List.nodup_nil (by simp) (by simp)
/-! ## What the text tells -/
theorem byteText_eq : ∀ b : UInt8, byteText b ≠ [] ∧ ∀ c ∈ byteText b, 32 < c ∧ c < 127 ∧ c ≠ 46 ∧ c ≠ 47 := allBytes (by decide +kernel)
theorem name_visible (e : List UInt8) : ∀ c ∈ nameText e, 32 < c ∧ c < 127 := by
  intro c hc; unfold nameText at hc; dsimp only at hc
  have part : ∀ l : Text, c ∈ l.flatMap byteText → 32 < c ∧ c < 127 := fun l h => by obtain ⟨b, _, h⟩ := List.mem_flatMap.1 h; have := (byteText_eq b).2 c h; exact ⟨this.1, this.2.1⟩
  rcases List.mem_append.1 hc with h | h
  · exact part _ h
  · split at h
    · simp at h
    · rcases List.mem_cons.1 h with rfl | h
      · decide
      · exact part _ h
/-- **A line for each entry:** whatever bytes a name has, its line has one newline, the last byte, and otherwise only visible characters and one space. -/
theorem line_visible (e : List UInt8) : ∃ t, lineOf e = t ++ [10] ∧ ∀ c ∈ t, 32 ≤ c ∧ c < 127 := by
  refine ⟨_, rfl, fun c hc => ?_⟩
  have nm : c ∈ nameText e → 32 ≤ c ∧ c < 127 := fun h => ⟨UInt8.le_of_lt (name_visible e c h).1, (name_visible e c h).2⟩
  split at hc
  · simp only [List.mem_append] at hc; rcases hc with (h | h) | h
    · exact (by decide : ∀ c ∈ txt "dir ", 32 ≤ c ∧ c < 127) c h
    · exact nm h
    · exact (by decide : ∀ c ∈ txt "/", 32 ≤ c ∧ c < 127) c h
  · simp only [List.mem_append] at hc; rcases hc with (h | h) | h
    · have := digits_small _ c h; simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.reduceToNat] at *; omega
    · exact (by decide : ∀ c ∈ txt " ", 32 ≤ c ∧ c < 127) c h
    · exact nm h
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
