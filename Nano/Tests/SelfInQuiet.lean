/- Nano/Tests/SelfInQuiet: step B towards `Nonempty SelfIn`.  `F inp j`: the meaning of def `j` of C's
source inside the whole program; `quiet`: the 354 push-free defs (`S`, closed under calls; checked by the kernel) never
report `cap`, on any input and any arguments. -/
import Nano.Tests.SelfInCapFree
import Nano.SelfHost.Cert.PC
import Nano.SelfHost.Cert.Asm

namespace Cert.CapFree
open NanoMain ParSpec

/-- the defs of C's source without a push whose callees are all in the list (generated: fixpoint over PC.all) -/
def S : List Nat := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 69, 70, 71, 73, 74, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 103, 104, 107, 108, 111, 112, 113, 115, 116, 119, 120, 122, 123, 127, 129, 130, 131, 132, 141, 143, 144, 145, 146, 148, 150, 152, 153, 154, 155, 156, 157, 158, 164, 165, 166, 167, 168, 172, 176, 180, 181, 184, 187, 188, 189, 190, 191, 199, 201, 203, 204, 207, 209, 210, 212, 214, 218, 220, 227, 238, 239, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 261, 262, 263, 264, 265, 266, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 345, 347, 355, 356, 358, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 374, 375, 377, 378, 379, 381, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 432, 436, 440, 445, 446, 450, 451, 453, 459, 463, 464, 466, 467, 468, 475, 476, 477, 478, 479, 480, 481, 483, 489, 492, 496, 497, 516, 517, 518, 519, 520, 521, 523, 524, 528, 533, 538, 539, 540, 541, 542, 543, 544, 545, 546, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567]

/-- every def in `S` has a push-free body calling only earlier members of `S` -/
theorem S_ok : (S.all fun j => match PC.all[j]? with
    | some d => nf (S.filter (· < j)) d.body
    | none => false) = true := by decide +kernel

/-- G5: no def of C's source calls itself (or a later def), so `means` gives each its `defMean` -/
theorem callsAll_C : callsAll 0 PC.all = true := by decide +kernel

/-- the meanings of the first `j` defs -/
def Pre (inp : List UInt8) (j : Nat) : List Fn := means inp κC [] (PC.all.take j)

theorem means_append (inp : List UInt8) (κ : Nat) : ∀ (p q : List DefA) (ms : List Fn),
    means inp κ ms (p ++ q) = means inp κ (means inp κ ms p) q
  | [], q, ms => rfl
  | d :: p, q, ms => by simp only [List.cons_append, means]; exact means_append inp κ p q _

theorem means_prefix (inp : List UInt8) (κ : Nat) : ∀ (p : List DefA) (ms : List Fn), ∃ r, means inp κ ms p = ms ++ r ∧ r.length = p.length
  | [], ms => ⟨[], by simp [means], rfl⟩
  | d :: p, ms => by
    obtain ⟨r, h1, h2⟩ := means_prefix inp κ p (ms ++ [defMeanX inp κ ms d])
    exact ⟨defMeanX inp κ ms d :: r, by simp only [means, h1, List.append_assoc, List.singleton_append], by simp [h2]⟩

/-- the meaning of def `j` inside the program -/
def F (inp : List UInt8) (j : Nat) (d : DefA) : Fn := defMean inp κC (Pre inp j) d

theorem pre_length (inp : List UInt8) (j : Nat) (hj : j ≤ PC.all.length) : (Pre inp j).length = j := by
  obtain ⟨r, h1, h2⟩ := means_prefix inp κC (PC.all.take j) []
  unfold Pre; rw [h1]; simp [h2]; omega

/-- looking up an earlier def in a prefix -/
theorem pre_get (inp : List UInt8) {i j : Nat} (hij : i < j) (hj : j ≤ PC.all.length) :
    (Pre inp j)[i]? = some (F inp i (PC.all[i]'(by omega))) := by
  have e : PC.all.take j = PC.all.take i ++ (PC.all[i]'(by omega) :: (PC.all.take j).drop (i + 1)) := by
    have h1 : (PC.all.take j).take i = PC.all.take i := by rw [List.take_take]; congr 1; omega
    have h2 : (PC.all.take j)[i]'(by simp; omega) = PC.all[i]'(by omega) := by simp
    have h3 := List.take_append_drop i (PC.all.take j)
    rw [List.drop_eq_getElem_cons (by simp; omega), h1, h2] at h3
    exact h3.symm
  unfold Pre
  rw [e, means_append]
  simp only [means]
  obtain ⟨r, h1, _⟩ := means_prefix inp κC ((PC.all.take j).drop (i + 1)) (means inp κC [] (PC.all.take i) ++ [defMeanX inp κC (means inp κC [] (PC.all.take i)) (PC.all[i]'(by omega))])
  rw [h1, List.append_assoc]
  have hl := pre_length inp i (by omega)
  unfold Pre at hl
  have hc : callsLt (means inp κC [] (PC.all.take i)).length (PC.all[i]'(by omega)).body = true := by
    rw [hl]; simpa using callsAll_get 0 PC.all callsAll_C i (by omega)
  rw [List.getElem?_append_right (by omega), hl, defMeanX_noself _ _ _ _ hc]; simp [F, Pre]

/-- **the push-free defs never report `cap`** -/
theorem quiet (inp : List UInt8) : ∀ (j : Nat) (hj : j < PC.all.length), j ∈ S → ∀ ps, F inp j (PC.all[j]) ps ≠ .error .cap := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro hj hS ps
    have hok := List.all_eq_true.mp S_ok j hS
    rw [List.getElem?_eq_getElem hj] at hok
    refine defMean_nocap (S := S.filter (· < j)) (fun i hi G hG ps' => ?_) hok ps
    simp only [List.mem_filter, decide_eq_true_eq] at hi
    rw [pre_get inp hi.2 (by omega)] at hG
    cases hG
    exact ih i hi.2 (by omega) hi.1 ps'

end Cert.CapFree
