/- Nano/Tests/SelfInQuiet: step B towards `Nonempty SelfIn`.  `F inp j`: the meaning of def `j` of C's
source inside the whole program; `quiet`: the 534 push-free defs (`S`, closed under calls; checked by the kernel) never
report `cap`, on any input and any arguments. -/
import Nano.Tests.SelfInCapFree
import Nano.SelfHost.Cert.PC
import Nano.SelfHost.Cert.Asm

namespace Cert.CapFree
open NanoMain ParSpec

/-- the defs of C's source without a push whose callees are all in the list (generated: fixpoint over PC.all) -/
def S : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 76, 77, 78, 80, 81, 82, 83, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 113, 114, 116, 121, 123, 124, 127, 128, 131, 132, 133, 135, 136, 139, 140, 142, 143, 147, 149, 150, 151, 152, 161, 163, 164, 165, 166, 168, 170, 172, 173, 174, 175, 176, 177, 178, 179, 185, 186, 187, 188, 189, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 203, 213, 214, 215, 216, 217, 218, 219, 223, 226, 228, 229, 236, 237, 239, 240, 241, 244, 245, 249, 250, 252, 253, 254, 255, 257, 258, 262, 264, 266, 268, 269, 270, 271, 272, 273, 274, 276, 277, 283, 284, 285, 286, 289, 290, 294, 295, 296, 297, 298, 299, 300, 301, 302, 309, 310, 311, 312, 313, 314, 315, 318, 319, 320, 321, 329, 332, 333, 334, 335, 336, 337, 341, 344, 345, 346, 347, 350, 356, 357, 358, 360, 361, 363, 364, 368, 372, 375, 376, 379, 380, 382, 383, 389, 396, 397, 398, 399, 400, 401, 404, 408, 409, 410, 413, 415, 416, 417, 422, 423, 424, 425, 426, 427, 432, 433, 434, 435, 443, 444, 445, 446, 447, 448, 449, 459, 460, 469, 471, 473, 474, 475, 477, 478, 479, 480, 486, 488, 491, 493, 495, 496, 497, 502, 504, 512, 513, 521, 526, 533, 534, 536, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 557, 558, 559, 560, 561, 562, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 664, 666, 674, 675, 677, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 695, 696, 698, 699, 700, 701, 703, 714, 715, 716, 717, 719, 720, 721, 722, 725, 728, 730, 731, 732, 733, 743, 744, 754, 755, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788, 789, 790, 791, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 808, 812, 814, 818, 824, 835, 836, 838, 839, 843, 845, 847, 852, 856, 857, 859, 860, 861, 862, 869, 870, 871, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 895]

/-- every def in `S` has a push-free body calling only earlier members of `S` -/
theorem S_ok : (S.all fun j => match PC.all[j]? with
    | some d => nf (S.filter (· < j)) d.body
    | none => false) = true := by decide +kernel

/-- G5: no def in `S` calls itself (or a later def), so `means` gives each its `defMean` (one def of C's source does, `t415`, the building stage) -/
theorem calls_S : (S.all fun j => match PC.all[j]? with
    | some d => callsLt j d.body
    | none => false) = true := by decide +kernel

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
theorem pre_get (inp : List UInt8) {i j : Nat} (hij : i < j) (hj : j ≤ PC.all.length) (hi : callsLt i (PC.all[i]'(by omega)).body = true) :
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
    rw [hl]; exact hi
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
    have hc := List.all_eq_true.mp calls_S i hi.1
    rw [List.getElem?_eq_getElem (by omega)] at hc
    rw [pre_get inp hi.2 (by omega) hc] at hG
    cases hG
    exact ih i hi.2 (by omega) hi.1 ps'

end Cert.CapFree
