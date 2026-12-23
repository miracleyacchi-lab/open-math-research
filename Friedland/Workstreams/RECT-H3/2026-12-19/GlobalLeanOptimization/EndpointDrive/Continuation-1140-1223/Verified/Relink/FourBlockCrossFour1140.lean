import FourBlockCross1059
namespace RectangularH3.Four.Multirow
open scoped BigOperators
noncomputable section
/-- The eighth native pure pair x=e3, y=e0+e1 imposes the literal
    extra equation. Four foreign cross spaces become independent lines
    in this same 4-dimensional radial kernel. -/
theorem cross_four_one_row1140
    (F : Fin 4→Fin 3→Fin 4→ℂ)
    (hr : ∀ t, radial1059 (F t))
    (hExtra : ∀ t, F t 0 3+F t 1 3=0)
    (ha : ∀ t j, ∑ i,xForeign1059 (Fin.castLE (by decide : 4≤5) t) i * F t j i=0)
    (hs : ∀ j i, ∑ t,F t j i=0) :
    ∀ t,F t=0 := by
  obtain ⟨r0_0,r0_1,r0_3,r0_4,r0_5,r0_9,r0_11⟩ := radial_reconstruct1059 (F 0) (hr 0)
  have a0_0 := ha 0 0
  change ∑ i,xForeign1059 (0 : Fin 5) i * F 0 0 i=0 at a0_0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_0
  try rw [r0_0] at a0_0
  try rw [r0_1] at a0_0
  try rw [r0_3] at a0_0
  try rw [r0_4] at a0_0
  try rw [r0_5] at a0_0
  try rw [r0_9] at a0_0
  try rw [r0_11] at a0_0
  have a0_1 := ha 0 1
  change ∑ i,xForeign1059 (0 : Fin 5) i * F 0 1 i=0 at a0_1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_1
  try rw [r0_0] at a0_1
  try rw [r0_1] at a0_1
  try rw [r0_3] at a0_1
  try rw [r0_4] at a0_1
  try rw [r0_5] at a0_1
  try rw [r0_9] at a0_1
  try rw [r0_11] at a0_1
  have a0_2 := ha 0 2
  change ∑ i,xForeign1059 (0 : Fin 5) i * F 0 2 i=0 at a0_2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_2
  try rw [r0_0] at a0_2
  try rw [r0_1] at a0_2
  try rw [r0_3] at a0_2
  try rw [r0_4] at a0_2
  try rw [r0_5] at a0_2
  try rw [r0_9] at a0_2
  try rw [r0_11] at a0_2
  have e0 := hExtra 0
  rw [r0_3] at e0
  have v0_6 : F 0 1 2 = (0:ℂ)*F 0 0 2 := by
    linear_combination ((-1) : ℂ)*(a0_1)
  have v0_7 : F 0 1 3 = (0:ℂ)*F 0 0 2 := by
    linear_combination ((-1/2) : ℂ)*(a0_0) + ((-3/2) : ℂ)*(a0_1) + ((3/2) : ℂ)*(e0)
  have v0_8 : F 0 2 0 = (0:ℂ)*F 0 0 2 := by
    linear_combination ((1) : ℂ)*(a0_2)
  have v0_10 : F 0 2 2 = (0:ℂ)*F 0 0 2 := by
    linear_combination ((1) : ℂ)*(a0_0) + ((3) : ℂ)*(a0_1) + ((-1) : ℂ)*(e0)
  obtain ⟨r1_0,r1_1,r1_3,r1_4,r1_5,r1_9,r1_11⟩ := radial_reconstruct1059 (F 1) (hr 1)
  have a1_0 := ha 1 0
  change ∑ i,xForeign1059 (1 : Fin 5) i * F 1 0 i=0 at a1_0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_0
  try rw [r1_0] at a1_0
  try rw [r1_1] at a1_0
  try rw [r1_3] at a1_0
  try rw [r1_4] at a1_0
  try rw [r1_5] at a1_0
  try rw [r1_9] at a1_0
  try rw [r1_11] at a1_0
  have a1_1 := ha 1 1
  change ∑ i,xForeign1059 (1 : Fin 5) i * F 1 1 i=0 at a1_1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_1
  try rw [r1_0] at a1_1
  try rw [r1_1] at a1_1
  try rw [r1_3] at a1_1
  try rw [r1_4] at a1_1
  try rw [r1_5] at a1_1
  try rw [r1_9] at a1_1
  try rw [r1_11] at a1_1
  have a1_2 := ha 1 2
  change ∑ i,xForeign1059 (1 : Fin 5) i * F 1 2 i=0 at a1_2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_2
  try rw [r1_0] at a1_2
  try rw [r1_1] at a1_2
  try rw [r1_3] at a1_2
  try rw [r1_4] at a1_2
  try rw [r1_5] at a1_2
  try rw [r1_9] at a1_2
  try rw [r1_11] at a1_2
  have e1 := hExtra 1
  rw [r1_3] at e1
  have v1_6 : F 1 1 2 = (-1:ℂ)*F 1 0 2 := by
    linear_combination ((1/2) : ℂ)*(a1_0) + ((1/2) : ℂ)*(a1_1) + ((1/2) : ℂ)*(e1)
  have v1_7 : F 1 1 3 = (1/2:ℂ)*F 1 0 2 := by
    linear_combination ((-1/4) : ℂ)*(a1_0) + ((-3/4) : ℂ)*(a1_1) + ((-1/4) : ℂ)*(e1)
  have v1_8 : F 1 2 0 = (0:ℂ)*F 1 0 2 := by
    linear_combination ((1) : ℂ)*(a1_2)
  have v1_10 : F 1 2 2 = (-1:ℂ)*F 1 0 2 := by
    linear_combination ((1/2) : ℂ)*(a1_0) + ((3/2) : ℂ)*(a1_1) + ((5/2) : ℂ)*(e1)
  obtain ⟨r2_0,r2_1,r2_3,r2_4,r2_5,r2_9,r2_11⟩ := radial_reconstruct1059 (F 2) (hr 2)
  have a2_0 := ha 2 0
  change ∑ i,xForeign1059 (2 : Fin 5) i * F 2 0 i=0 at a2_0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a2_0
  try rw [r2_0] at a2_0
  try rw [r2_1] at a2_0
  try rw [r2_3] at a2_0
  try rw [r2_4] at a2_0
  try rw [r2_5] at a2_0
  try rw [r2_9] at a2_0
  try rw [r2_11] at a2_0
  have a2_1 := ha 2 1
  change ∑ i,xForeign1059 (2 : Fin 5) i * F 2 1 i=0 at a2_1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a2_1
  try rw [r2_0] at a2_1
  try rw [r2_1] at a2_1
  try rw [r2_3] at a2_1
  try rw [r2_4] at a2_1
  try rw [r2_5] at a2_1
  try rw [r2_9] at a2_1
  try rw [r2_11] at a2_1
  have a2_2 := ha 2 2
  change ∑ i,xForeign1059 (2 : Fin 5) i * F 2 2 i=0 at a2_2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a2_2
  try rw [r2_0] at a2_2
  try rw [r2_1] at a2_2
  try rw [r2_3] at a2_2
  try rw [r2_4] at a2_2
  try rw [r2_5] at a2_2
  try rw [r2_9] at a2_2
  try rw [r2_11] at a2_2
  have e2 := hExtra 2
  rw [r2_3] at e2
  have v2_6 : F 2 1 2 = (-1:ℂ)*F 2 0 2 := by
    linear_combination ((1/2) : ℂ)*(a2_0) + ((1/2) : ℂ)*(a2_1)
  have v2_7 : F 2 1 3 = (1:ℂ)*F 2 0 2 := by
    linear_combination ((-1/2) : ℂ)*(a2_0) + ((-3/2) : ℂ)*(a2_1)
  have v2_8 : F 2 2 0 = (0:ℂ)*F 2 0 2 := by
    linear_combination ((1) : ℂ)*(a2_2)
  have v2_10 : F 2 2 2 = (-2:ℂ)*F 2 0 2 := by
    linear_combination ((1) : ℂ)*(a2_0) + ((3) : ℂ)*(a2_1) + ((2) : ℂ)*(e2)
  obtain ⟨r3_0,r3_1,r3_3,r3_4,r3_5,r3_9,r3_11⟩ := radial_reconstruct1059 (F 3) (hr 3)
  have a3_0 := ha 3 0
  change ∑ i,xForeign1059 (3 : Fin 5) i * F 3 0 i=0 at a3_0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a3_0
  try rw [r3_0] at a3_0
  try rw [r3_1] at a3_0
  try rw [r3_3] at a3_0
  try rw [r3_4] at a3_0
  try rw [r3_5] at a3_0
  try rw [r3_9] at a3_0
  try rw [r3_11] at a3_0
  have a3_1 := ha 3 1
  change ∑ i,xForeign1059 (3 : Fin 5) i * F 3 1 i=0 at a3_1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a3_1
  try rw [r3_0] at a3_1
  try rw [r3_1] at a3_1
  try rw [r3_3] at a3_1
  try rw [r3_4] at a3_1
  try rw [r3_5] at a3_1
  try rw [r3_9] at a3_1
  try rw [r3_11] at a3_1
  have a3_2 := ha 3 2
  change ∑ i,xForeign1059 (3 : Fin 5) i * F 3 2 i=0 at a3_2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a3_2
  try rw [r3_0] at a3_2
  try rw [r3_1] at a3_2
  try rw [r3_3] at a3_2
  try rw [r3_4] at a3_2
  try rw [r3_5] at a3_2
  try rw [r3_9] at a3_2
  try rw [r3_11] at a3_2
  have e3 := hExtra 3
  rw [r3_3] at e3
  have v3_2 : F 3 0 2 = (0:ℂ)*F 3 2 0 := by
    linear_combination ((1) : ℂ)*(a3_0)
  have v3_6 : F 3 1 2 = (0:ℂ)*F 3 2 0 := by
    linear_combination ((1) : ℂ)*(a3_1)
  have v3_7 : F 3 1 3 = (0:ℂ)*F 3 2 0 := by
    linear_combination ((-1/2) : ℂ)*(a3_2) + ((1) : ℂ)*(e3)
  have v3_10 : F 3 2 2 = (0:ℂ)*F 3 2 0 := by
    linear_combination ((1) : ℂ)*(a3_2)
  have q0 := hs 0 2
  norm_num [Fin.sum_univ_four] at q0
  try rw [v0_6] at q0
  try rw [v0_7] at q0
  try rw [v0_8] at q0
  try rw [v0_10] at q0
  try rw [v1_6] at q0
  try rw [v1_7] at q0
  try rw [v1_8] at q0
  try rw [v1_10] at q0
  try rw [v2_6] at q0
  try rw [v2_7] at q0
  try rw [v2_8] at q0
  try rw [v2_10] at q0
  try rw [v3_2] at q0
  try rw [v3_6] at q0
  try rw [v3_7] at q0
  try rw [v3_10] at q0
  have q1 := hs 1 2
  norm_num [Fin.sum_univ_four] at q1
  try rw [v0_6] at q1
  try rw [v0_7] at q1
  try rw [v0_8] at q1
  try rw [v0_10] at q1
  try rw [v1_6] at q1
  try rw [v1_7] at q1
  try rw [v1_8] at q1
  try rw [v1_10] at q1
  try rw [v2_6] at q1
  try rw [v2_7] at q1
  try rw [v2_8] at q1
  try rw [v2_10] at q1
  try rw [v3_2] at q1
  try rw [v3_6] at q1
  try rw [v3_7] at q1
  try rw [v3_10] at q1
  have q2 := hs 1 3
  norm_num [Fin.sum_univ_four] at q2
  try rw [v0_6] at q2
  try rw [v0_7] at q2
  try rw [v0_8] at q2
  try rw [v0_10] at q2
  try rw [v1_6] at q2
  try rw [v1_7] at q2
  try rw [v1_8] at q2
  try rw [v1_10] at q2
  try rw [v2_6] at q2
  try rw [v2_7] at q2
  try rw [v2_8] at q2
  try rw [v2_10] at q2
  try rw [v3_2] at q2
  try rw [v3_6] at q2
  try rw [v3_7] at q2
  try rw [v3_10] at q2
  have q3 := hs 2 0
  norm_num [Fin.sum_univ_four] at q3
  try rw [v0_6] at q3
  try rw [v0_7] at q3
  try rw [v0_8] at q3
  try rw [v0_10] at q3
  try rw [v1_6] at q3
  try rw [v1_7] at q3
  try rw [v1_8] at q3
  try rw [v1_10] at q3
  try rw [v2_6] at q3
  try rw [v2_7] at q3
  try rw [v2_8] at q3
  try rw [v2_10] at q3
  try rw [v3_2] at q3
  try rw [v3_6] at q3
  try rw [v3_7] at q3
  try rw [v3_10] at q3
  have z0_2 : F 0 0 2=0 := by
    linear_combination ((1) : ℂ)*(q0) + ((1) : ℂ)*(q1)
  have z1_2 : F 1 0 2=0 := by
    linear_combination ((-2) : ℂ)*(q1) + ((-2) : ℂ)*(q2)
  have z2_2 : F 2 0 2=0 := by
    linear_combination ((1) : ℂ)*(q1) + ((2) : ℂ)*(q2)
  have z3_8 : F 3 2 0=0 := by
    linear_combination ((1) : ℂ)*(q3)
  intro t
  funext j i
  fin_cases t <;> fin_cases j <;> fin_cases i <;>
    simp [*]

#print axioms cross_four_one_row1140
end
end RectangularH3.Four.Multirow
