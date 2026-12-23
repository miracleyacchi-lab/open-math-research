import FourBlockCross1059
namespace RectangularH3.Four.Multirow
open scoped BigOperators
noncomputable section
/-- Two foreign two-dimensional kernels with one row of equal weights,
    on the very same seven-point radial block as cross_five_two_rows. -/
theorem cross_two_one_row1059
    (F G : Fin 3→Fin 4→ℂ) (hr : radial1059 F)
    (hf : ∀ j, ∑ i,xForeign1059 0 i * F j i=0)
    (hg : ∀ j, ∑ i,xForeign1059 1 i * G j i=0)
    (hs : ∀ j i, F j i+G j i=0) :
    F=0 ∧ G=0 := by
  have hgf : G=fun j i=> -F j i := by
    funext j i
    linear_combination hs j i
  have hg' : ∀ j, ∑ i,xForeign1059 1 i * F j i=0 := by
    intro j
    have h := hg j
    rw [hgf] at h
    simp [mul_neg,Finset.sum_neg_distrib] at h
    exact h
  obtain ⟨r0,r1,r3,r4,r5,r9,r11⟩ := radial_reconstruct1059 F hr
  have a0_0 := hf 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_0
  try rw [r0] at a0_0
  try rw [r1] at a0_0
  try rw [r3] at a0_0
  try rw [r4] at a0_0
  try rw [r5] at a0_0
  try rw [r9] at a0_0
  try rw [r11] at a0_0
  have a0_1 := hf 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_1
  try rw [r0] at a0_1
  try rw [r1] at a0_1
  try rw [r3] at a0_1
  try rw [r4] at a0_1
  try rw [r5] at a0_1
  try rw [r9] at a0_1
  try rw [r11] at a0_1
  have a0_2 := hf 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_2
  try rw [r0] at a0_2
  try rw [r1] at a0_2
  try rw [r3] at a0_2
  try rw [r4] at a0_2
  try rw [r5] at a0_2
  try rw [r9] at a0_2
  try rw [r11] at a0_2
  have a1_0 := hg' 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_0
  try rw [r0] at a1_0
  try rw [r1] at a1_0
  try rw [r3] at a1_0
  try rw [r4] at a1_0
  try rw [r5] at a1_0
  try rw [r9] at a1_0
  try rw [r11] at a1_0
  have a1_1 := hg' 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_1
  try rw [r0] at a1_1
  try rw [r1] at a1_1
  try rw [r3] at a1_1
  try rw [r4] at a1_1
  try rw [r5] at a1_1
  try rw [r9] at a1_1
  try rw [r11] at a1_1
  have a1_2 := hg' 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_2
  try rw [r0] at a1_2
  try rw [r1] at a1_2
  try rw [r3] at a1_2
  try rw [r4] at a1_2
  try rw [r5] at a1_2
  try rw [r9] at a1_2
  try rw [r11] at a1_2
  have z2 : F 0 2=0 := by
    linear_combination ((1/6) : ℂ)*a0_0 + ((5/3) : ℂ)*a0_1 + ((1/2) : ℂ)*a1_0 + ((1/3) : ℂ)*a1_1
  have z6 : F 1 2=0 := by
    linear_combination ((-1) : ℂ)*a0_1
  have z7 : F 1 3=0 := by
    linear_combination ((1/2) : ℂ)*a0_1 + ((-1/2) : ℂ)*a1_1
  have z8 : F 2 0=0 := by
    linear_combination ((1) : ℂ)*a0_2
  have z10 : F 2 2=0 := by
    linear_combination ((2/3) : ℂ)*a0_0 + ((5/3) : ℂ)*a0_1 + ((1/3) : ℂ)*a1_1
  have hzero : F=0 := by
    funext j i
    fin_cases j <;> fin_cases i <;> simp [*]
  exact ⟨hzero,by funext j i; simp [hgf,hzero]⟩

#print axioms cross_two_one_row1059
end
end RectangularH3.Four.Multirow
