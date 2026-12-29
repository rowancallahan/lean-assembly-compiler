/- Nano/Tests/SelfInQuiet: step B towards `Nonempty SelfIn`.  `F inp j`: the meaning of def `j` of C's
source inside the whole program; `quiet`: the 436 push-free defs (`S`, closed under calls; checked by the kernel) never
report `cap`, on any input and any arguments. -/
import Nano.Tests.SelfInCapFree
import Nano.SelfHost.Cert.PC
import Nano.SelfHost.Cert.Asm

namespace Cert.CapFree
open NanoMain ParSpec

/-- the defs of C's source without a push whose callees are all in the list (generated: fixpoint over PC.all) -/
def S : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 71, 72, 73, 75, 76, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 105, 106, 108, 113, 115, 116, 119, 120, 123, 124, 125, 127, 128, 131, 132, 134, 135, 139, 141, 142, 143, 144, 153, 155, 156, 157, 158, 160, 162, 164, 165, 166, 167, 168, 169, 170, 171, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 195, 205, 206, 207, 208, 209, 210, 211, 215, 218, 220, 221, 228, 229, 231, 232, 235, 236, 240, 241, 243, 244, 245, 246, 248, 249, 252, 254, 257, 261, 262, 263, 266, 268, 269, 274, 275, 276, 277, 278, 279, 282, 283, 284, 285, 286, 287, 288, 298, 299, 308, 310, 312, 313, 314, 316, 317, 318, 319, 325, 327, 330, 332, 334, 335, 336, 341, 343, 351, 352, 360, 365, 372, 373, 375, 378, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 397, 398, 399, 400, 401, 402, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 497, 499, 507, 508, 510, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 528, 529, 531, 532, 533, 534, 536, 547, 548, 549, 550, 552, 553, 554, 555, 558, 561, 563, 564, 565, 566, 575, 576, 584, 585, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 636, 639, 641, 645, 650, 654, 655, 657, 658, 662, 664, 670, 674, 675, 677, 678, 679, 686, 687, 688, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 708]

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
