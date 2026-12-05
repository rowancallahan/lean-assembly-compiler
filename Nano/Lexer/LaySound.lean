/- Nano/Lexer/LaySound: **C's layout check is `LaySpec.layOk`**: `l10_eq : C.l10 x = bv (LaySpec.layOk x)` for every
text shorter than 2^32 - 8 bytes (C's scan `l9` simulates the spec's `go` step for step: same fuel, same branches; the
state Buf encodes the spec state, `Enc`).  Parts: LaySound1 (scanners), LaySound2 (state encoding, positions, token
steps), LaySound3 (words, an arm, scalar writes, bounds). -/
import Nano.Lexer.LaySound3
namespace LaySpec
open C

theorem Bnd_upd {s s' : St} {B : Nat} (Bd : Bnd s B) (hps : s'.ps = s.ps) (hpk : s'.pk ≤ 2) (hdc : s'.dcol ≤ B + 1)
    (hd : s'.depth ≤ B) (hc : s'.col ≤ B) : Bnd s' B :=
  ⟨Bd.B32, hc, hpk, hdc, hd, hps ▸ Bd.len, hps ▸ Bd.ps⟩

theorem toNat_lt_len {x : List UInt8} {i : UInt64} (hx : x.length < 2 ^ 32) : (i < len x) ↔ i.toNat < x.length :=
  LexSpec.lt_len hx

/-- the scan -/
theorem l9_eq : ∀ (n : Nat) (x : List UInt8) (i : UInt64) (h : Buf) (s : St), x.length + 8 < 2 ^ 32 →
    i.toNat ≤ x.length + 2 → Enc h s → Bnd s i.toNat → h.length ≤ 9 + 4 * i.toNat →
    l9 n x i h = bv (go n x i.toNat s)
  | 0, x, i, h, s, hx, hi, E, Bd, hl => by
      simp only [l9, go]
      by_cases a : i.toNat < x.length
      · rw [if_pos ((toNat_lt_len (by omega)).2 a), if_pos a]; rfl
      · rw [if_neg (fun e => a ((toNat_lt_len (by omega)).1 e)), if_neg a]; exact E.ok
  | n + 1, x, i, h, s, hx, hi, E, Bd, hl => by
      have hx' : x.length < 2 ^ 32 := by omega
      have K : ∀ (j' : UInt64) (h' : Buf) (s' : St) (j : Nat), j'.toNat = j → j ≤ x.length + 2 → Enc h' s' →
          Bnd s' j → h'.length ≤ 9 + 4 * j → l9 n x j' h' = bv (go n x j s') := by
        intro j' h' s' j hj a b c d; subst hj; exact l9_eq n x j' h' s' hx a b c d
      simp only [l9, go]
      by_cases a : i.toNat < x.length
      case neg => rw [if_neg (fun e => a ((toNat_lt_len hx').1 e)), if_neg a]; exact E.ok
      rw [if_pos ((toNat_lt_len hx').2 a), if_pos a]
      -- notation
      have Bc := Bd.col; have Bdc := Bd.dcol; have Bdp := Bd.depth; have Bl := Bd.len; have Bpk := Bd.pk
      have i1 : (i + 1).toNat = i.toNat + 1 := inc1 (by omega)
      have i2 : (i + 2).toNat = i.toNat + 2 := inc2 (by omega)
      have i3 : (i + 3).toNat = i.toNat + 3 := inc3 (by omega)
      have p0 : bget h 0 = s.col.toUInt64 := E.col
      have p1 : bget h 1 = bv s.bol := E.bol
      have p6 : bget h 6 = s.depth.toUInt64 := E.depth
      have ka : ∀ m : Nat, m ≤ 3 → s.col.toUInt64 + m.toUInt64 = (s.col + m).toUInt64 := by
        intro m hm; apply UInt64.toNat_inj.1
        rw [uadd (by rw [u64_of _ (by omega), u64_of _ (by omega)]; omega), u64_of _ (by omega), u64_of _ (by omega),
          u64_of _ (by omega)]
      have k1 : s.col.toUInt64 + 1 = (s.col + 1).toUInt64 := ka 1 (by omega)
      have k2 : s.col.toUInt64 + 2 = (s.col + 2).toUInt64 := ka 2 (by omega)
      have k3 : s.col.toUInt64 + 3 = (s.col + 3).toUInt64 := ka 3 (by omega)
      have w0 : (s0 (rd x i) == 1) = LexSpec.isW (x.getD i.toNat 0) := by
        rw [LexSpec.rd_eq, LexSpec.s0_eq]; cases LexSpec.isW (x.getD i.toNat 0) <;> rfl
      have Bm : ∀ j, i.toNat ≤ j → j ≤ x.length + 2 → Bnd s j := fun j h1 h2 => Bnd_mono Bd h1 (by omega)
      have L0 : ∀ j, i.toNat ≤ j → h.length ≤ 9 + 4 * j := fun j h1 => by omega
      have b1 : byte x (i.toNat + 1) ≠ 0 → i.toNat + 1 < x.length := fun e => byte_pos e
      have b2 : byte x (i.toNat + 2) ≠ 0 → i.toNat + 2 < x.length := fun e => byte_pos e
      simp only [rdb, i1, i2, p0, p1, p6, k1, k2, k3, w0, UInt64.reduceToNat]
      -- an operator byte (any byte after which only the column moves by `m`)
      have OP : ∀ (kk m : Nat), kk ≤ 2 → 1 ≤ m → m ≤ 3 → i.toNat + m ≤ x.length + 2 →
          l9 n x (i + m.toUInt64) (l16 h kk.toUInt64 (s.col + m).toUInt64) =
            bv (go n x (i.toNat + m) (opTok s kk (s.col + m))) := by
        intro kk m hk h1 h2 h3
        exact K _ _ _ _ (inc m (by omega) (by omega)) h3 (l16_eq E kk (s.col + m))
          (Bnd_op (Bm _ (by omega) h3) hk (by omega)) (by rw [len_l16]; omega)
      have OP1 := OP 0 1 (by omega) (by omega) (by omega) (by omega)
      have OPc : ∀ kk : Nat, kk ≤ 2 → l9 n x (i + 1) (l16 h kk.toUInt64 (s.col + 1).toUInt64) =
          bv (go n x (i.toNat + 1) (opTok s kk (s.col + 1))) := fun kk hk => OP kk 1 hk (by omega) (by omega) (by omega)
      -- the cases of the byte
      by_cases c10 : (byte x i.toNat == 10) = true
      · rw [if_pos c10, if_pos c10]
        exact K _ _ _ _ i1 (by omega) (Enc_ws E 0 true)
          (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by simp)) (by simp [len_bset]; omega)
      rw [if_neg c10, if_neg c10]
      by_cases c32 : (byte x i.toNat == 32) = true
      · rw [if_pos c32, if_pos c32]
        exact K _ _ _ _ i1 (by omega) (Enc_sp E (s.col + 1))
          (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) (by simp [len_bset]; omega)
      rw [if_neg c32, if_neg c32]
      by_cases c13 : (byte x i.toNat == 13) = true
      · rw [if_pos c13, if_pos c13]
        exact K _ _ _ _ i1 (by omega) (Enc_sp E (s.col + 1))
          (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) (by simp [len_bset]; omega)
      rw [if_neg c13, if_neg c13]
      by_cases c45 : (byte x i.toNat == 45) = true
      · rw [if_pos c45, if_pos c45]
        by_cases d45 : (byte x (i.toNat + 1) == 45) = true
        · rw [if_pos d45, if_pos d45]
          have hl1 := b1 (by simp at d45; omega)
          have hs : (s12 (len' x) x (i + 2) 10).toNat = findB x.length x (i.toNat + 2) 10 := by
            have := s12_eq' x.length x (i + 2) 10 hx' (by omega) (by omega); rw [i2] at this; exact this
          have fge := findB_ge x.length x (i.toNat + 2) 10
          have fle := findB_le x.length x (i.toNat + 2) 10 (by omega)
          exact K _ _ _ _ hs (by omega) (Enc_adj E)
            (Bnd_upd (Bm _ (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) (by simp [len_bset]; omega)
        · rw [if_neg d45, if_neg d45]; exact OPc 0 (by omega)
      rw [if_neg c45, if_neg c45]
      by_cases c47 : (byte x i.toNat == 47) = true
      · rw [if_pos c47, if_pos c47]
        by_cases d45 : (byte x (i.toNat + 1) == 45) = true
        · rw [if_pos d45, if_pos d45]
          have hl1 := b1 (by simp at d45; omega)
          -- a comment body from `p` at column `c` (newline flag `w`): the C triple, then the spec's
          have CB : ∀ (p c : Nat) (w : Bool), p ≤ x.length + 2 → c ≤ p → i.toNat + 2 ≤ p →
              l3 x.length x p.toUInt64 0 c.toUInt64 (if w = true then 1 else 0) = tri (blk x.length x p 0 c w) ∧
              let r := blk x.length x p 0 c w; r.2.1 ≤ r.1 ∧ r.1 ≤ x.length + 2 ∧ p ≤ r.1 := by
            intro p c w hp hc hpi
            refine ⟨?_, blk_bnd x.length x p 0 c w hp hc⟩
            rw [l3_eq x.length x _ 0 _ _ hx' (by rw [u64_of _ (by omega)]; omega) (by simp)
              (by rw [u64_of _ (by omega), u64_of _ (by omega)]; omega) (by cases w <;> simp),
              u64_of p (by omega), u64_of c (by omega)]
            simp only [UInt64.reduceToNat]; cases w <;> rfl
          by_cases e45 : (byte x (i.toNat + 2) == 45) = true
          · rw [if_pos e45, if_pos e45]
            have hl2 := b2 (by simp at e45; omega)
            rw [show len' x = x.length from rfl, l4_eq x.length x (i + 3) (s.col + 3).toUInt64 0 hx' (by omega)
              (by rw [i3, u64_of _ (by omega)]; omega) (Or.inl rfl), i3, u64_of _ (show s.col + 3 < 2 ^ 64 by omega),
              show ((0 : UInt64) == 1) = false from rfl]
            have pb := pre_bnd x.length x (i.toNat + 3) (s.col + 3) false (by omega) (by omega)
            rcases hp : pre x.length x (i.toNat + 3) (s.col + 3) false with ⟨q1, q2, q3⟩
            rw [hp] at pb; simp only at pb
            simp only [tri]
            obtain ⟨cb, bb⟩ := CB q1 q2 q3 (by omega) (by omega) (by omega)
            simp only [cb]
            rcases hr : blk x.length x q1 0 q2 q3 with ⟨r1, r2, r3⟩
            rw [hr] at bb; simp only at bb
            simp only [tri]
            exact K _ _ _ _ (u64_of r1 (by omega)) (by omega) (l14_eq E (Bm r1 (by omega) (by omega)) r2)
              (Bnd_hdr (Bm r1 (by omega) (by omega)) (by omega)) (by rw [len_l14]; omega)
          rw [if_neg e45, if_neg e45]
          by_cases e33 : (byte x (i.toNat + 2) == 33) = true
          · rw [if_pos e33, if_pos e33]
            have hl2 := b2 (by simp at e33; omega)
            rw [show len' x = x.length from rfl, l4_eq x.length x (i + 3) (s.col + 3).toUInt64 0 hx' (by omega)
              (by rw [i3, u64_of _ (by omega)]; omega) (Or.inl rfl), i3, u64_of _ (show s.col + 3 < 2 ^ 64 by omega),
              show ((0 : UInt64) == 1) = false from rfl]
            have pb := pre_bnd x.length x (i.toNat + 3) (s.col + 3) false (by omega) (by omega)
            rcases hp : pre x.length x (i.toNat + 3) (s.col + 3) false with ⟨q1, q2, q3⟩
            rw [hp] at pb; simp only at pb
            simp only [tri]
            obtain ⟨cb, bb⟩ := CB q1 q2 q3 (by omega) (by omega) (by omega)
            simp only [cb]
            rcases hr : blk x.length x q1 0 q2 q3 with ⟨r1, r2, r3⟩
            rw [hr] at bb; simp only at bb
            simp only [tri]
            exact K _ _ _ _ (u64_of r1 (by omega)) (by omega) (Enc_ws' E r2 (r3 || s.bol) _ (by cases r3 <;> rfl))
              (Bnd_upd (Bm r1 (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega)
                (by dsimp only; omega)) (by simp [len_bset]; omega)
          rw [if_neg e33, if_neg e33]
          rw [show len' x = x.length from rfl, show i + 2 = (i.toNat + 2).toUInt64 from
              UInt64.toNat_inj.1 (by rw [i2, u64_of _ (by omega)])]
          obtain ⟨cb, bb⟩ := CB (i.toNat + 2) (s.col + 2) false (by omega) (by omega) (by omega)
          simp only [show (if false = true then (1 : UInt64) else 0) = 0 from rfl] at cb
          simp only [cb]
          rcases hr : blk x.length x (i.toNat + 2) 0 (s.col + 2) false with ⟨r1, r2, r3⟩
          rw [hr] at bb; simp only at bb
          simp only [tri]
          exact K _ _ _ _ (u64_of r1 (by omega)) (by omega) (Enc_ws' E r2 (r3 || s.bol) _ (by cases r3 <;> rfl))
            (Bnd_upd (Bm r1 (by omega) (by omega)) rfl Bpk (by dsimp only; omega) (by dsimp only; omega)
              (by dsimp only; omega)) (by simp [len_bset]; omega)
        · rw [if_neg d45, if_neg d45]; exact OPc 0 (by omega)
      rw [if_neg c47, if_neg c47]
      by_cases c124 : (byte x i.toNat == 124) = true
      · rw [if_pos c124, if_pos c124]
        by_cases d124 : (byte x (i.toNat + 1) == 124) = true
        · rw [if_pos d124, if_pos d124]
          have hl1 := b1 (by simp at d124; omega)
          by_cases e124 : (byte x (i.toNat + 2) == 124) = true
          · rw [if_pos e124, if_pos e124]
            have hl2 := b2 (by simp at e124; omega)
            exact OP 0 3 (by omega) (by omega) (by omega) (by omega)
          · rw [if_neg e124, if_neg e124]; exact OP 0 2 (by omega) (by omega) (by omega) (by omega)
        · rw [if_neg d124, if_neg d124]
          obtain ⟨E2, L2⟩ := l17_eq E Bd (by omega) hl
          exact K _ _ _ _ i1 (by omega) E2 (Bnd_bar (Bm _ (by omega) (by omega)) (by omega) (by omega)) L2
      rw [if_neg c124, if_neg c124]
      by_cases c64 : (byte x i.toNat == 64) = true
      · rw [if_pos c64, if_pos c64]
        by_cases d91 : (byte x (i.toNat + 1) == 91) = true
        · rw [if_pos d91, if_pos d91]
          have hl1 := b1 (by simp at d91; omega)
          have hs : (s12 (len' x) x (i + 2) 93).toNat = findB x.length x (i.toNat + 2) 93 := by
            have := s12_eq' x.length x (i + 2) 93 hx' (by omega) (by omega); rw [i2] at this; exact this
          have fge := findB_ge x.length x (i.toNat + 2) 93
          have fle := findB_le x.length x (i.toNat + 2) 93 (by omega)
          generalize hj : s12 (len' x) x (i + 2) 93 = j at hs
          have j1 : (j + 1).toNat = findB x.length x (i.toNat + 2) 93 + 1 := by rw [inc1 (by omega), hs]
          have cj : s.col.toUInt64 + (j + 1 - i) = (s.col + (findB x.length x (i.toNat + 2) 93 + 1 - i.toNat)).toUInt64 := by
            apply UInt64.toNat_inj.1
            rw [uadd (by rw [usub (by rw [j1]; omega), j1, u64_of _ (by omega)]; omega), usub (by rw [j1]; omega), j1,
              u64_of _ (by omega), u64_of _ (by omega)]
          rw [cj]
          exact K _ _ _ _ j1 (by omega) (l14_eq E (Bm _ (by omega) (by omega)) _)
            (Bnd_hdr (Bm _ (by omega) (by omega)) (by omega)) (by rw [len_l14]; omega)
        · rw [if_neg d91, if_neg d91]; exact OPc 0 (by omega)
      rw [if_neg c64, if_neg c64]
      by_cases c40 : (byte x i.toNat == 40) = true
      · rw [if_pos c40, if_pos c40]
        have Et := l13_eq E (Bm (i.toNat + 1) (by omega) (by omega)) true false (s.col + 1)
        have dd : s.depth.toUInt64 + 1 = (s.depth + 1).toUInt64 := by
          apply UInt64.toNat_inj.1; rw [inc1 (by rw [u64_of _ (by omega)]; omega), u64_of _ (by omega), u64_of _ (by omega)]
        rw [dd]
        exact K _ _ _ _ i1 (by omega) (Enc_depth Et (s.depth + 1))
          (Bnd_upd (Bm _ (by omega) (by omega)) rfl (by dsimp only [tok]; split <;> omega) (by dsimp only [tok]; omega)
            (by dsimp only [tok]; omega) (by dsimp only [tok]; omega)) (by simp [len_bset, len_l13]; omega)
      rw [if_neg c40, if_neg c40]
      by_cases c41 : (byte x i.toNat == 41) = true
      · rw [if_pos c41, if_pos c41]
        have B1 := Bm (i.toNat + 1) (by omega) (by omega)
        have Et : Enc (l13 h 0 1 (s.col + 1).toUInt64) (tok s false true (s.col + 1)) := l13_eq E B1 false true (s.col + 1)
        have Bt := Bnd_tok B1 false true (show s.col + 1 ≤ i.toNat + 1 by omega)
        obtain ⟨E7, L7⟩ := l7_eq (len' x) _ _ (i.toNat + 1) s.depth Et Bt (by omega)
          (by show s.ps.length ≤ x.length; omega)
        have dd : (if (s.depth.toUInt64 == 0) = true then (0 : UInt64) else s.depth.toUInt64 - 1) = (s.depth - 1).toUInt64 := by
          have z0 : (s.depth.toUInt64 == 0) = (s.depth == 0) := nbeq (b := 0) (by omega) (by omega)
          simp only [z0]
          by_cases z : s.depth = 0
          · simp [z]
          · simp only [beq_iff_eq, z, if_false]; apply UInt64.toNat_inj.1
            rw [usub (by rw [u64_of _ (by omega)]; simp; omega), u64_of _ (by omega), u64_of _ (by omega)]; simp
        rw [dd]
        have Bp := Bnd_suffix Bt (popTo_suffix s.depth s.ps).choose_spec
        exact K _ _ _ _ i1 (by omega) (Enc_depth E7 (s.depth - 1))
          (Bnd_upd Bp rfl (by dsimp only [tok]; simp) (by dsimp only [tok]; omega) (by dsimp only [tok]; omega)
            (by dsimp only [tok]; omega)) (by rw [len_bset, L7, len_l13]; omega)
      rw [if_neg c41, if_neg c41]
      by_cases c91 : (byte x i.toNat == 91) = true
      · rw [if_pos c91, if_pos c91]
        have B1 := Bm (i.toNat + 1) (by omega) (by omega)
        exact K _ _ _ _ i1 (by omega) (l13_eq E B1 true false (s.col + 1))
          (Bnd_tok B1 true false (by omega)) (by rw [len_l13]; omega)
      rw [if_neg c91, if_neg c91]
      by_cases c93 : (byte x i.toNat == 93) = true
      · rw [if_pos c93, if_pos c93]
        have B1 := Bm (i.toNat + 1) (by omega) (by omega)
        exact K _ _ _ _ i1 (by omega) (l13_eq E B1 false true (s.col + 1))
          (Bnd_tok B1 false true (by omega)) (by rw [len_l13]; omega)
      rw [if_neg c93, if_neg c93]
      by_cases c59 : (byte x i.toNat == 59) = true
      · rw [if_pos c59, if_pos c59]
        have B1 := Bm (i.toNat + 1) (by omega) (by omega)
        have Et : Enc (l13 h 0 0 (s.col + 1).toUInt64) (tok s false false (s.col + 1)) := l13_eq E B1 false false (s.col + 1)
        have Bt := Bnd_tok B1 false false (show s.col + 1 ≤ i.toNat + 1 by omega)
        have g8 : bget (l13 h 0 0 (s.col + 1).toUInt64) 8 = s.ps.length.toUInt64 := Et.sp
        simp only [g8]
        rw [l8_eq (len' x) _ s.ps (i.toNat + 1) s.depth Et.ps (by omega) Bt.ps Bt.len (by omega)
          (by show s.ps.length ≤ x.length; omega)]
        cases hp : popLet s.depth s.ps with
        | none =>
          simp only [Option.map_none, Option.getD_none]
          have e : ({ tok s false false (s.col + 1) with ps := s.ps } : St) = tok s false false (s.col + 1) := rfl
          rw [show ((0 : Nat).toUInt64 == 0) = true from rfl, if_pos rfl, e]
          exact K _ _ _ _ i1 (by omega) Et Bt (by rw [len_l13]; omega)
        | some r =>
          simp only [Option.map_some, Option.getD_some]
          obtain ⟨pre, hpre⟩ := popLet_suffix s.depth s.ps r hp
          have hrl : r.length + 1 ≤ x.length := by have := congrArg List.length hpre; simp at this; omega
          have z : ((r.length + 1).toUInt64 == 0) = false := by rw [ub, u64_of _ (by omega)]; simp
          have m1 : (r.length + 1).toUInt64 - 1 = r.length.toUInt64 := UInt64.toNat_inj.1 (by
              rw [usub (by rw [u64_of _ (by omega)]; simp), u64_of _ (by omega), u64_of _ (by omega)]; simp)
          simp only [z, Bool.false_eq_true, if_false, m1]
          exact K _ _ _ _ i1 (by omega) (Enc_suffix Et (pre := pre) hpre) (Bnd_suffix Bt (pre := pre) hpre)
            (by rw [len_bset, len_l13]; omega)
      rw [if_neg c59, if_neg c59]
      by_cases c61 : (byte x i.toNat == 61) = true
      · rw [if_pos c61, if_pos c61]
        by_cases d62 : (byte x (i.toNat + 1) == 62) = true
        · rw [if_pos d62, if_pos d62]
          have hl1 := b1 (by simp at d62; omega)
          exact OP 2 2 (by omega) (by omega) (by omega) (by omega)
        · rw [if_neg d62, if_neg d62]; exact OPc 0 (by omega)
      rw [if_neg c61, if_neg c61]
      by_cases cw0 : LexSpec.isW (x.getD i.toNat 0) = true
      · rw [if_pos cw0, if_pos cw0]
        have hs : (s1 (len' x) x i).toNat = wordEnd x.length x i.toNat := s1_eq' x.length x i hx' (by omega)
        have wg : i.toNat < wordEnd x.length x i.toNat := by
          obtain ⟨m, hm⟩ : ∃ m, x.length = m + 1 := ⟨x.length - 1, by omega⟩
          rw [hm]; exact wordEnd_gt m x i.toNat a cw0
        have wl := wordEnd_le x.length x i.toNat (by omega)
        generalize hj : s1 (len' x) x i = j at hs
        have ij : i = (i.toNat).toUInt64 := UInt64.toNat_inj.1 (by rw [u64_of _ (by omega)])
        have jj : j = (wordEnd x.length x i.toNat).toUInt64 := UInt64.toNat_inj.1 (by rw [hs, u64_of _ (by omega)])
        have W := l19_eq x i.toNat (wordEnd x.length x i.toNat) hx' wg wl E Bd hl
        rw [← ij, ← jj] at W
        exact K _ _ _ _ hs (by omega) W.1 W.2.2 W.2.1
      rw [if_neg cw0, if_neg cw0]
      have cwb : cw (byte x i.toNat) ≤ 1 := by unfold cw; split <;> (try split) <;> simp
      have l2e : (l2 (byte x i.toNat).toUInt64).toNat = cw (byte x i.toNat) := l2_eq _ (byte_lt x i.toNat)
      have kc : s.col.toUInt64 + l2 (byte x i.toNat).toUInt64 = (s.col + cw (byte x i.toNat)).toUInt64 := by
        apply UInt64.toNat_inj.1; rw [uadd (by rw [l2e, u64_of _ (by omega)]; omega), l2e, u64_of _ (by omega),
          u64_of _ (by omega)]
      rw [rd_eq', kc]
      exact K _ _ _ _ i1 (by omega) (l16_eq E 0 _) (Bnd_op (Bm _ (by omega) (by omega)) (by omega) (by omega))
        (by rw [len_l16]; omega)

/-- **C's layout check is the spec** -/
theorem l10_eq (x : List UInt8) (hx : x.length + 8 < 2 ^ 32) : l10 x = bv (layOk x) := by
  unfold l10 layOk
  apply l9_eq _ x 0 _ _ hx (by simp) _ ⟨by decide, by simp, by simp, by simp, by simp, by simp,
    fun e he => by simp at he⟩ (by simp [bpush, bnew])
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, ⟨0, rfl, by simp⟩⟩

/-- soundness: C accepts only texts the spec accepts -/
theorem l10_sound (x : List UInt8) (hx : x.length + 8 < 2 ^ 32) (h : l10 x = 1) : layOk x = true := by
  rw [l10_eq x hx] at h; cases e : layOk x
  · rw [e] at h; exact absurd h (by decide)
  · rfl

end LaySpec
