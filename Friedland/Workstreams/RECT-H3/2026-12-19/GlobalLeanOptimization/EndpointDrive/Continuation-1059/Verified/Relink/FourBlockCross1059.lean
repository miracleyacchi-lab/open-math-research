import FourBlockRadial1059
namespace RectangularH3.Four.Multirow
noncomputable section
open scoped BigOperators

def xForeign1059 : Fin 5→Fin 4→ℂ := ![![(1 : ℂ), (-1 : ℂ), (-1 : ℂ), (1 : ℂ)], ![(1 : ℂ), (1 : ℂ), (1 : ℂ), (-1 : ℂ)], ![(1 : ℂ), (1 : ℂ), (1 : ℂ), (0 : ℂ)], ![(0 : ℂ), (0 : ℂ), (1 : ℂ), (0 : ℂ)], ![(1 : ℂ), (0 : ℂ), (-1 : ℂ), (-1 : ℂ)]]
def gammaForeign1059 : Fin 2→Fin 5→ℂ := ![![(1 : ℂ), (0 : ℂ), (1 : ℂ), (1 : ℂ), (1 : ℂ)], ![(0 : ℂ), (1 : ℂ), (1 : ℂ), (-1 : ℂ), (2 : ℂ)]]
/-- Five two-dimensional cross spaces in a single raw radial block,
    delivered by two common relation rows. -/
theorem cross_five_two_rows1059
    (F : Fin 5→Fin 3→Fin 4→ℂ)
    (hr : ∀ t, radial1059 (F t))
    (ha : ∀ t j, ∑ i,xForeign1059 t i * F t j i=0)
    (hΓ : ∀ l j i, ∑ t,gammaForeign1059 l t*F t j i=0) :
    ∀ t, F t=0 := by
  obtain ⟨r0_0,r0_1,r0_3,r0_4,r0_5,r0_9,r0_11⟩ := radial_reconstruct1059 (F 0) (hr 0)
  have a0_0 := ha 0 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_0
  try rw [r0_0] at a0_0
  try rw [r0_1] at a0_0
  try rw [r0_3] at a0_0
  try rw [r0_4] at a0_0
  try rw [r0_5] at a0_0
  try rw [r0_9] at a0_0
  try rw [r0_11] at a0_0
  have a0_1 := ha 0 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_1
  try rw [r0_0] at a0_1
  try rw [r0_1] at a0_1
  try rw [r0_3] at a0_1
  try rw [r0_4] at a0_1
  try rw [r0_5] at a0_1
  try rw [r0_9] at a0_1
  try rw [r0_11] at a0_1
  have a0_2 := ha 0 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a0_2
  try rw [r0_0] at a0_2
  try rw [r0_1] at a0_2
  try rw [r0_3] at a0_2
  try rw [r0_4] at a0_2
  try rw [r0_5] at a0_2
  try rw [r0_9] at a0_2
  try rw [r0_11] at a0_2
  obtain ⟨r1_0,r1_1,r1_3,r1_4,r1_5,r1_9,r1_11⟩ := radial_reconstruct1059 (F 1) (hr 1)
  have a1_0 := ha 1 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_0
  try rw [r1_0] at a1_0
  try rw [r1_1] at a1_0
  try rw [r1_3] at a1_0
  try rw [r1_4] at a1_0
  try rw [r1_5] at a1_0
  try rw [r1_9] at a1_0
  try rw [r1_11] at a1_0
  have a1_1 := ha 1 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_1
  try rw [r1_0] at a1_1
  try rw [r1_1] at a1_1
  try rw [r1_3] at a1_1
  try rw [r1_4] at a1_1
  try rw [r1_5] at a1_1
  try rw [r1_9] at a1_1
  try rw [r1_11] at a1_1
  have a1_2 := ha 1 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a1_2
  try rw [r1_0] at a1_2
  try rw [r1_1] at a1_2
  try rw [r1_3] at a1_2
  try rw [r1_4] at a1_2
  try rw [r1_5] at a1_2
  try rw [r1_9] at a1_2
  try rw [r1_11] at a1_2
  obtain ⟨r2_0,r2_1,r2_3,r2_4,r2_5,r2_9,r2_11⟩ := radial_reconstruct1059 (F 2) (hr 2)
  have a2_0 := ha 2 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a2_0
  try rw [r2_0] at a2_0
  try rw [r2_1] at a2_0
  try rw [r2_3] at a2_0
  try rw [r2_4] at a2_0
  try rw [r2_5] at a2_0
  try rw [r2_9] at a2_0
  try rw [r2_11] at a2_0
  have a2_1 := ha 2 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a2_1
  try rw [r2_0] at a2_1
  try rw [r2_1] at a2_1
  try rw [r2_3] at a2_1
  try rw [r2_4] at a2_1
  try rw [r2_5] at a2_1
  try rw [r2_9] at a2_1
  try rw [r2_11] at a2_1
  have a2_2 := ha 2 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a2_2
  try rw [r2_0] at a2_2
  try rw [r2_1] at a2_2
  try rw [r2_3] at a2_2
  try rw [r2_4] at a2_2
  try rw [r2_5] at a2_2
  try rw [r2_9] at a2_2
  try rw [r2_11] at a2_2
  obtain ⟨r3_0,r3_1,r3_3,r3_4,r3_5,r3_9,r3_11⟩ := radial_reconstruct1059 (F 3) (hr 3)
  have a3_0 := ha 3 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a3_0
  try rw [r3_0] at a3_0
  try rw [r3_1] at a3_0
  try rw [r3_3] at a3_0
  try rw [r3_4] at a3_0
  try rw [r3_5] at a3_0
  try rw [r3_9] at a3_0
  try rw [r3_11] at a3_0
  have a3_1 := ha 3 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a3_1
  try rw [r3_0] at a3_1
  try rw [r3_1] at a3_1
  try rw [r3_3] at a3_1
  try rw [r3_4] at a3_1
  try rw [r3_5] at a3_1
  try rw [r3_9] at a3_1
  try rw [r3_11] at a3_1
  have a3_2 := ha 3 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a3_2
  try rw [r3_0] at a3_2
  try rw [r3_1] at a3_2
  try rw [r3_3] at a3_2
  try rw [r3_4] at a3_2
  try rw [r3_5] at a3_2
  try rw [r3_9] at a3_2
  try rw [r3_11] at a3_2
  obtain ⟨r4_0,r4_1,r4_3,r4_4,r4_5,r4_9,r4_11⟩ := radial_reconstruct1059 (F 4) (hr 4)
  have a4_0 := ha 4 0
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a4_0
  try rw [r4_0] at a4_0
  try rw [r4_1] at a4_0
  try rw [r4_3] at a4_0
  try rw [r4_4] at a4_0
  try rw [r4_5] at a4_0
  try rw [r4_9] at a4_0
  try rw [r4_11] at a4_0
  have a4_1 := ha 4 1
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a4_1
  try rw [r4_0] at a4_1
  try rw [r4_1] at a4_1
  try rw [r4_3] at a4_1
  try rw [r4_4] at a4_1
  try rw [r4_5] at a4_1
  try rw [r4_9] at a4_1
  try rw [r4_11] at a4_1
  have a4_2 := ha 4 2
  norm_num [xForeign1059,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at a4_2
  try rw [r4_0] at a4_2
  try rw [r4_1] at a4_2
  try rw [r4_3] at a4_2
  try rw [r4_4] at a4_2
  try rw [r4_5] at a4_2
  try rw [r4_9] at a4_2
  try rw [r4_11] at a4_2
  have h0_6 : F 0 1 2 = 0 := by
    linear_combination ((-1) : ℂ)*(a0_1)
  have h0_7 : F 0 1 3 = ((-3/2) : ℂ)*(F 0 2 2) := by
    linear_combination ((1) : ℂ)*(a0_0) + ((3) : ℂ)*(a0_1)
  have h0_8 : F 0 2 0 = 0 := by
    linear_combination ((1) : ℂ)*(a0_2)
  have h1_2 : F 1 0 2 = ((5/2) : ℂ)*(F 1 1 3) + ((1/4) : ℂ)*(F 1 2 2) := by
    linear_combination ((1/2) : ℂ)*(a1_0) + ((3/2) : ℂ)*(a1_1)
  have h1_6 : F 1 1 2 = ((-2) : ℂ)*(F 1 1 3) := by
    linear_combination ((-1) : ℂ)*(a1_1)
  have h1_8 : F 1 2 0 = 0 := by
    linear_combination ((1) : ℂ)*(a1_2)
  have h2_6 : F 2 1 2 = ((-1) : ℂ)*(F 2 0 2) := by
    linear_combination ((1/2) : ℂ)*(a2_0) + ((1/2) : ℂ)*(a2_1)
  have h2_7 : F 2 1 3 = ((1) : ℂ)*(F 2 0 2) := by
    linear_combination ((-1/2) : ℂ)*(a2_0) + ((-3/2) : ℂ)*(a2_1)
  have h2_8 : F 2 2 0 = 0 := by
    linear_combination ((1) : ℂ)*(a2_2)
  have h3_2 : F 3 0 2 = 0 := by
    linear_combination ((1) : ℂ)*(a3_0)
  have h3_6 : F 3 1 2 = 0 := by
    linear_combination ((1) : ℂ)*(a3_1)
  have h3_10 : F 3 2 2 = 0 := by
    linear_combination ((1) : ℂ)*(a3_2)
  have h4_6 : F 4 1 2 = 0 := by
    linear_combination ((1/2) : ℂ)*(a4_0) + ((1/4) : ℂ)*(a4_1)
  have h4_7 : F 4 1 3 = 0 := by
    linear_combination ((-1/2) : ℂ)*(a4_0) + ((-3/4) : ℂ)*(a4_1)
  have h4_10 : F 4 2 2 = ((1) : ℂ)*(F 4 2 0) := by
    linear_combination ((-1) : ℂ)*(a4_2)
  have g0_0 := hΓ 0 0 2
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g0_0
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g0_0
  try rw [h0_6] at g0_0
  try rw [h0_7] at g0_0
  try rw [h0_8] at g0_0
  try rw [h1_2] at g0_0
  try rw [h1_6] at g0_0
  try rw [h1_8] at g0_0
  try rw [h2_6] at g0_0
  try rw [h2_7] at g0_0
  try rw [h2_8] at g0_0
  try rw [h3_2] at g0_0
  try rw [h3_6] at g0_0
  try rw [h3_10] at g0_0
  try rw [h4_6] at g0_0
  try rw [h4_7] at g0_0
  try rw [h4_10] at g0_0
  have g0_1 := hΓ 0 1 2
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g0_1
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g0_1
  try rw [h0_6] at g0_1
  try rw [h0_7] at g0_1
  try rw [h0_8] at g0_1
  try rw [h1_2] at g0_1
  try rw [h1_6] at g0_1
  try rw [h1_8] at g0_1
  try rw [h2_6] at g0_1
  try rw [h2_7] at g0_1
  try rw [h2_8] at g0_1
  try rw [h3_2] at g0_1
  try rw [h3_6] at g0_1
  try rw [h3_10] at g0_1
  try rw [h4_6] at g0_1
  try rw [h4_7] at g0_1
  try rw [h4_10] at g0_1
  have g0_2 := hΓ 0 1 3
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g0_2
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g0_2
  try rw [h0_6] at g0_2
  try rw [h0_7] at g0_2
  try rw [h0_8] at g0_2
  try rw [h1_2] at g0_2
  try rw [h1_6] at g0_2
  try rw [h1_8] at g0_2
  try rw [h2_6] at g0_2
  try rw [h2_7] at g0_2
  try rw [h2_8] at g0_2
  try rw [h3_2] at g0_2
  try rw [h3_6] at g0_2
  try rw [h3_10] at g0_2
  try rw [h4_6] at g0_2
  try rw [h4_7] at g0_2
  try rw [h4_10] at g0_2
  have g0_3 := hΓ 0 2 0
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g0_3
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g0_3
  try rw [h0_6] at g0_3
  try rw [h0_7] at g0_3
  try rw [h0_8] at g0_3
  try rw [h1_2] at g0_3
  try rw [h1_6] at g0_3
  try rw [h1_8] at g0_3
  try rw [h2_6] at g0_3
  try rw [h2_7] at g0_3
  try rw [h2_8] at g0_3
  try rw [h3_2] at g0_3
  try rw [h3_6] at g0_3
  try rw [h3_10] at g0_3
  try rw [h4_6] at g0_3
  try rw [h4_7] at g0_3
  try rw [h4_10] at g0_3
  have g0_4 := hΓ 0 2 2
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g0_4
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g0_4
  try rw [h0_6] at g0_4
  try rw [h0_7] at g0_4
  try rw [h0_8] at g0_4
  try rw [h1_2] at g0_4
  try rw [h1_6] at g0_4
  try rw [h1_8] at g0_4
  try rw [h2_6] at g0_4
  try rw [h2_7] at g0_4
  try rw [h2_8] at g0_4
  try rw [h3_2] at g0_4
  try rw [h3_6] at g0_4
  try rw [h3_10] at g0_4
  try rw [h4_6] at g0_4
  try rw [h4_7] at g0_4
  try rw [h4_10] at g0_4
  have g1_0 := hΓ 1 0 2
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g1_0
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g1_0
  try rw [h0_6] at g1_0
  try rw [h0_7] at g1_0
  try rw [h0_8] at g1_0
  try rw [h1_2] at g1_0
  try rw [h1_6] at g1_0
  try rw [h1_8] at g1_0
  try rw [h2_6] at g1_0
  try rw [h2_7] at g1_0
  try rw [h2_8] at g1_0
  try rw [h3_2] at g1_0
  try rw [h3_6] at g1_0
  try rw [h3_10] at g1_0
  try rw [h4_6] at g1_0
  try rw [h4_7] at g1_0
  try rw [h4_10] at g1_0
  have g1_1 := hΓ 1 1 2
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g1_1
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g1_1
  try rw [h0_6] at g1_1
  try rw [h0_7] at g1_1
  try rw [h0_8] at g1_1
  try rw [h1_2] at g1_1
  try rw [h1_6] at g1_1
  try rw [h1_8] at g1_1
  try rw [h2_6] at g1_1
  try rw [h2_7] at g1_1
  try rw [h2_8] at g1_1
  try rw [h3_2] at g1_1
  try rw [h3_6] at g1_1
  try rw [h3_10] at g1_1
  try rw [h4_6] at g1_1
  try rw [h4_7] at g1_1
  try rw [h4_10] at g1_1
  have g1_2 := hΓ 1 1 3
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g1_2
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g1_2
  try rw [h0_6] at g1_2
  try rw [h0_7] at g1_2
  try rw [h0_8] at g1_2
  try rw [h1_2] at g1_2
  try rw [h1_6] at g1_2
  try rw [h1_8] at g1_2
  try rw [h2_6] at g1_2
  try rw [h2_7] at g1_2
  try rw [h2_8] at g1_2
  try rw [h3_2] at g1_2
  try rw [h3_6] at g1_2
  try rw [h3_10] at g1_2
  try rw [h4_6] at g1_2
  try rw [h4_7] at g1_2
  try rw [h4_10] at g1_2
  have g1_3 := hΓ 1 2 0
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g1_3
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g1_3
  try rw [h0_6] at g1_3
  try rw [h0_7] at g1_3
  try rw [h0_8] at g1_3
  try rw [h1_2] at g1_3
  try rw [h1_6] at g1_3
  try rw [h1_8] at g1_3
  try rw [h2_6] at g1_3
  try rw [h2_7] at g1_3
  try rw [h2_8] at g1_3
  try rw [h3_2] at g1_3
  try rw [h3_6] at g1_3
  try rw [h3_10] at g1_3
  try rw [h4_6] at g1_3
  try rw [h4_7] at g1_3
  try rw [h4_10] at g1_3
  have g1_4 := hΓ 1 2 2
  norm_num [gammaForeign1059,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail,Function.comp_apply] at g1_4
  rw [show Fin.succ (2:Fin 4)=(3:Fin 5) by decide,show (Fin.succ (2:Fin 3)).succ=(4:Fin 5) by decide] at g1_4
  try rw [h0_6] at g1_4
  try rw [h0_7] at g1_4
  try rw [h0_8] at g1_4
  try rw [h1_2] at g1_4
  try rw [h1_6] at g1_4
  try rw [h1_8] at g1_4
  try rw [h2_6] at g1_4
  try rw [h2_7] at g1_4
  try rw [h2_8] at g1_4
  try rw [h3_2] at g1_4
  try rw [h3_6] at g1_4
  try rw [h3_10] at g1_4
  try rw [h4_6] at g1_4
  try rw [h4_7] at g1_4
  try rw [h4_10] at g1_4
  have z0_2 : F 0 0 2=0 := by
    linear_combination ((1) : ℂ)*(g0_0) + ((1) : ℂ)*(g0_1) + ((-1/12) : ℂ)*(g0_2) + ((-1/24) : ℂ)*(g0_3) + ((-1/8) : ℂ)*(g0_4) + ((-1/2) : ℂ)*(g1_0) + ((-2/3) : ℂ)*(g1_1) + ((-1/12) : ℂ)*(g1_2) + ((-1/24) : ℂ)*(g1_3) + ((1/8) : ℂ)*(g1_4)
  have z0_10 : F 0 2 2=0 := by
    linear_combination ((-1) : ℂ)*(g0_1) + ((-2/3) : ℂ)*(g0_2) + ((-1/3) : ℂ)*(g1_1) + ((-2/3) : ℂ)*(g1_2)
  have z1_7 : F 1 1 3=0 := by
    linear_combination ((1/2) : ℂ)*(g0_1) + ((-1/2) : ℂ)*(g1_1)
  have z1_10 : F 1 2 2=0 := by
    linear_combination ((-1) : ℂ)*(g0_1) + ((-2/3) : ℂ)*(g0_2) + ((-1/3) : ℂ)*(g0_3) + ((-1) : ℂ)*(g0_4) + ((-1/3) : ℂ)*(g1_1) + ((-2/3) : ℂ)*(g1_2) + ((-1/3) : ℂ)*(g1_3) + ((1) : ℂ)*(g1_4)
  have z2_2 : F 2 0 2=0 := by
    linear_combination ((-1) : ℂ)*(g0_1)
  have z2_10 : F 2 2 2=0 := by
    linear_combination ((1) : ℂ)*(g0_1) + ((2/3) : ℂ)*(g0_2) + ((-1/3) : ℂ)*(g0_3) + ((1) : ℂ)*(g0_4) + ((1/3) : ℂ)*(g1_1) + ((2/3) : ℂ)*(g1_2) + ((-1/3) : ℂ)*(g1_3)
  have z3_7 : F 3 1 3=0 := by
    linear_combination ((-1/2) : ℂ)*(g0_1) + ((-1/2) : ℂ)*(g1_1) + ((-1) : ℂ)*(g1_2)
  have z3_8 : F 3 2 0=0 := by
    linear_combination ((2/3) : ℂ)*(g0_3) + ((-1/3) : ℂ)*(g1_3)
  have z4_2 : F 4 0 2=0 := by
    linear_combination ((1/12) : ℂ)*(g0_2) + ((1/24) : ℂ)*(g0_3) + ((1/8) : ℂ)*(g0_4) + ((1/2) : ℂ)*(g1_0) + ((2/3) : ℂ)*(g1_1) + ((1/12) : ℂ)*(g1_2) + ((1/24) : ℂ)*(g1_3) + ((-1/8) : ℂ)*(g1_4)
  have z4_8 : F 4 2 0=0 := by
    linear_combination ((1/3) : ℂ)*(g0_3) + ((1/3) : ℂ)*(g1_3)
  intro t
  funext j i
  fin_cases t <;> fin_cases j <;> fin_cases i <;>
    simp [*]

#print axioms cross_five_two_rows1059
end
end RectangularH3.Four.Multirow
