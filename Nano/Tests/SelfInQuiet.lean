/- Nano/Tests/SelfInQuiet: step B towards `Nonempty SelfIn`.  `F inp j`: the meaning of def `j` of C's
source inside the whole program; `quiet`: the 502 push-free defs (`S`, closed under calls; checked by the kernel) never
report `cap`, on any input and any arguments. -/
import Nano.Tests.SelfInCapFree
import Nano.SelfHost.Cert.PC
import Nano.SelfHost.Cert.Asm

namespace Cert.CapFree
open NanoMain ParSpec

/-- the defs of C's source without a push whose callees are all in the list (generated: fixpoint over PC.all) -/
def S : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 77, 78, 79, 81, 82, 83, 84, 87, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 114, 115, 117, 122, 124, 125, 128, 129, 132, 133, 134, 136, 137, 140, 141, 143, 144, 148, 150, 151, 152, 153, 162, 164, 165, 166, 167, 169, 171, 173, 174, 175, 176, 177, 178, 179, 180, 186, 187, 188, 189, 190, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 214, 215, 216, 217, 218, 219, 220, 224, 227, 229, 230, 237, 238, 240, 241, 242, 245, 246, 250, 251, 253, 254, 255, 256, 258, 259, 263, 265, 267, 269, 270, 271, 272, 273, 274, 275, 277, 278, 284, 285, 286, 287, 290, 291, 295, 296, 297, 298, 299, 300, 301, 302, 303, 310, 311, 312, 313, 314, 315, 316, 319, 320, 321, 322, 330, 333, 334, 335, 336, 337, 338, 342, 345, 349, 350, 351, 354, 356, 357, 358, 363, 364, 365, 366, 367, 368, 373, 374, 375, 376, 384, 385, 386, 387, 388, 389, 390, 400, 401, 410, 412, 414, 415, 416, 418, 419, 420, 421, 427, 429, 432, 434, 436, 437, 438, 443, 445, 453, 454, 462, 467, 474, 475, 477, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 498, 499, 500, 501, 502, 503, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 602, 604, 612, 613, 615, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 633, 634, 636, 637, 638, 639, 641, 652, 653, 654, 655, 657, 658, 659, 660, 663, 666, 668, 669, 670, 671, 681, 682, 692, 693, 706, 707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 731, 732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 746, 750, 752, 756, 761, 772, 773, 775, 776, 780, 782, 788, 792, 793, 795, 796, 797, 798, 805, 806, 807, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 829]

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
