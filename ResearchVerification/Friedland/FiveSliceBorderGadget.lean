import ResearchVerification.Friedland.GroupedCollisionGlue

/-! The fixed five-slice border gadget from the odd width-two border
proof (Friedland/Research/2026-12-07/assigned-square-parent-universal-border/PROOF.md,
section 2.3). Scale the five coupled-coordinate columns by t_i^3
to remove their rational denominators. An exact modular left inverse
certifies injectivity of this actual 16 by 15 system over C. -/

namespace ResearchVerification.Friedland.FiveSliceBorderGadget

def xs : Fin 4 → Fin 5 → ℤ :=
  ![![47,51,76,95,3], ![14,83,95,25,31], ![87,42,27,83,25], ![41,65,55,8,2]]
def ys : Fin 4 → Fin 2 → ℤ :=
  ![![87,76], ![84,54], ![82,33], ![45,79]]
def zs : Fin 4 → Fin 2 → ℤ :=
  ![![12,30], ![12,45], ![98,13], ![38,40]]

def slope (i : Fin 5) : ℤ := i.val+1

/-- First five columns are the coupled variables after scaling; the
next five and last five are the independent old covectors. -/
def gadget : Matrix (Fin 16) (Fin 15) ℤ := fun r c =>
  let j : Fin 4 := ⟨r.val/4,by omega⟩
  let i : Fin 5 := ⟨c.val%5,by omega⟩
  let t := slope i
  let x := xs j i
  let k := c.val/5
  match r.val%4 with
  | 0 => if k=0 then x*zs j 0*t^3 else if k=1 then x*zs j 1 else 0
  | 1 => if k=0 then x*zs j 0*t^4 else if k=1 then x*zs j 1*t else 0
  | 2 => if k=0 then x*ys j 0 else if k=2 then x*ys j 1 else 0
  | _ => if k=0 then x*ys j 0*t^2 else if k=2 then x*ys j 1*t^2 else 0

def leftInverseData : Array ℤ := #[
  0, 16, 100, 99, 100, 53, 9, 34, 38, 34, 58, 46, 57, 2, 64, 22,
  0, 19, 1, 37, 94, 20, 43, 81, 71, 53, 1, 85, 98, 75, 38, 53,
  0, 19, 50, 65, 89, 58, 67, 14, 90, 53, 1, 11, 60, 81, 91, 60,
  0, 15, 98, 54, 68, 80, 44, 25, 35, 95, 1, 74, 61, 5, 35, 7,
  0, 51, 92, 49, 38, 92, 67, 23, 29, 20, 57, 18, 44, 63, 13, 70,
  0, 39, 18, 70, 98, 54, 87, 57, 47, 14, 13, 16, 77, 76, 29, 80,
  0, 35, 54, 64, 27, 21, 43, 40, 92, 83, 50, 58, 95, 20, 36, 87,
  0, 65, 84, 4, 25, 50, 80, 99, 96, 25, 60, 35, 27, 10, 69, 10,
  0, 52, 45, 28, 100, 50, 69, 52, 47, 16, 81, 88, 9, 16, 12, 40,
  0, 72, 10, 79, 99, 62, 91, 54, 2, 96, 57, 44, 81, 25, 68, 77,
  0, 83, 17, 0, 76, 96, 65, 54, 54, 88, 60, 59, 58, 19, 56, 65,
  0, 65, 50, 86, 23, 21, 34, 60, 73, 75, 10, 38, 85, 11, 46, 57,
  0, 4, 50, 56, 69, 98, 76, 15, 14, 59, 85, 77, 81, 79, 98, 47,
  0, 99, 56, 8, 77, 53, 32, 10, 44, 21, 35, 78, 9, 59, 35, 67,
  0, 7, 25, 31, 0, 59, 71, 13, 44, 78, 84, 55, 27, 66, 40, 69
]

def leftInverse : Matrix (Fin 15) (Fin 16) ℤ :=
  fun i j => leftInverseData[i.val*16+j.val]?.getD 0

def quotientData : Array ℤ := #[
  24806, 108748, 331392, 1219188, 862471, 2942, 10246, 13905, 7346, 5835, 13074, 36518, 88108, 151908, 30878,
  24151, 169386, 516255, 1794527, 1256928, 5174, 12872, 15640, 8367, 4220, 7635, 39394, 87225, 102741, 55864,
  23802, 158577, 513940, 1857388, 1320983, 5073, 14931, 19884, 10163, 6830, 9857, 34801, 74145, 93185, 15436,
  25344, 142373, 450156, 2440035, 1832054, 3660, 11930, 16820, 10705, 8240, 9371, 25719, 57161, 107759, 29805,
  19858, 114725, 403227, 951390, 697374, 3809, 14504, 22129, 12381, 7805, 10454, 34775, 73992, 84881, 20513,
  17259, 136855, 452745, 913348, 629606, 4660, 15100, 20599, 10207, 5995, 8510, 44215, 101140, 110189, 35599,
  32441, 167730, 486525, 2514742, 1687806, 4615, 8482, 10741, 10271, 3765, 11809, 44298, 96777, 121648, 36732,
  25073, 120185, 350367, 1343028, 904054, 3331, 8591, 13645, 12149, 4860, 9686, 33247, 66330, 51068, 50899,
  23495, 100361, 303390, 955203, 650601, 2773, 10454, 15675, 10628, 5545, 9959, 33004, 67965, 91745, 44587,
  25652, 167798, 553173, 2478428, 1752769, 4828, 14849, 21345, 16689, 7684, 11754, 48448, 107274, 132609, 40933,
  26614, 162345, 534135, 2537969, 1855937, 5072, 16140, 24638, 19254, 9760, 8755, 33250, 61748, 47718, 38659,
  26283, 154748, 471177, 2337950, 1511026, 4398, 8333, 11648, 12922, 3610, 10181, 43433, 103431, 137978, 40534,
  28373, 154196, 509085, 1639984, 1297274, 4513, 16787, 23226, 9515, 9110, 13685, 36484, 71676, 112883, 29158,
  20230, 106363, 373746, 1157386, 709644, 4025, 13501, 21117, 16537, 5885, 9061, 26739, 47465, 57440, 24141,
  26925, 140853, 445059, 2073521, 1530384, 3342, 9750, 13833, 8144, 5785, 10056, 31414, 60478, 74274, 23048
]

def quotientMatrix : Matrix (Fin 15) (Fin 15) ℤ :=
  fun i j => quotientData[i.val*15+j.val]?.getD 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_integer_product (i j : Fin 15) :
    (leftInverse * gadget) i j = (if i=j then 1 else 0)+101*quotientMatrix i j := by
  have h : ∀ i j : Fin 15,
      (leftInverse * gadget) i j = (if i=j then 1 else 0)+101*quotientMatrix i j := by
    decide +kernel
  exact h i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_left_inverse_mod :
    leftInverse.map (Int.castRingHom (ZMod 101)) *
      gadget.map (Int.castRingHom (ZMod 101)) = 1 := by
  rw [← Matrix.map_mul]
  ext i j
  simp only [Matrix.map_apply,Int.castRingHom_apply,exact_integer_product,Int.cast_add,Int.cast_mul]
  have hz : (101 : ZMod 101)=0 := by decide
  rw [hz,zero_mul,add_zero]
  by_cases h : i=j <;> simp [h,Matrix.one_apply]

set_option maxRecDepth 4096 in
theorem transpose_surjective :
    Function.Surjective (gadget.map (Int.castRingHom ℂ)).transpose.mulVec := by
  let : Fact (Nat.Prime 101) := ⟨by decide⟩
  have h : gadget.transpose.map (Int.castRingHom (ZMod 101)) *
      leftInverse.transpose.map (Int.castRingHom (ZMod 101)) = 1 := by
    change (gadget.map (Int.castRingHom (ZMod 101))).transpose *
      (leftInverse.map (Int.castRingHom (ZMod 101))).transpose = 1
    have H := congrArg Matrix.transpose exact_left_inverse_mod
    rw [Matrix.transpose_mul,Matrix.transpose_one] at H
    exact H
  exact GroupedCollisionGlue.modular_right_inverse_lift 101 gadget.transpose leftInverse.transpose h

theorem injective : Function.Injective (gadget.map (Int.castRingHom ℂ)).mulVec := by
  let M := gadget.map (Int.castRingHom ℂ)
  obtain ⟨A,hA⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp transpose_surjective
  have hL : A.transpose*M=1 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] using
      congrArg Matrix.transpose hA
  intro f g h
  change M.mulVec f=M.mulVec g at h
  have H := congrArg A.transpose.mulVec h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL] at H
  simpa using H

#print axioms exact_left_inverse_mod
#print axioms injective

end ResearchVerification.Friedland.FiveSliceBorderGadget
