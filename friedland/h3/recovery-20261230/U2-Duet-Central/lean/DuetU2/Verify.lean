import DuetU2.Degeneration
import DuetU2.Interpolation
import DuetU2.Generic
import DuetU2.Lemma85First
import DuetU2.Factorization
import DuetU2.LeadingDegree
import DuetU2.Strip

/-! 型の照合と公理の確認。各定理が propext, Classical.choice, Quot.sound 以外の公理に
依存しないことを `#print axioms` で記録する。 -/

open RectangularH3.DuetU2

#print axioms exists_eval_ne_zero_avoid
#print axioms exists_common_nonroot
#print axioms exists_ne_zero_eval_ne_zero
#print axioms ne_zero_of_eq_X_pow_mul
#print axioms det_eq_of_scaled
#print axioms det_ne_zero_of_limit
#print axioms det_ne_zero_of_two_step_limit
#print axioms exists_two_step_point
#print axioms exists_det_ne_zero_of_limit
#print axioms exists_det_ne_zero_of_two_step_limit
#print axioms le_rank_of_det_submatrix_ne_zero
#print axioms exists_rank_ge_of_limit
#print axioms exists_rank_ge_simultaneous
#print axioms complex_exists_det_ne_zero_of_two_step_limit
#print axioms lagrange_coeff_ne_zero
#print axioms shifted_vandermonde_eq
#print axioms det_shifted_vandermonde_ne_zero
#print axioms cond_mulVec_eq_of_zero
#print axioms vandermonde_kernel_coord_ne_zero
#print axioms vandermonde_kernel_exists
#print axioms vandermonde_kernel_unique
#print axioms exists_cols_of_le_rank
#print axioms exists_minor_of_le_rank
#print axioms le_rank_iff_exists_minor
#print axioms det_map_eval
#print axioms genericRankGE_of_point
#print axioms exists_point_of_genericRankGE
#print axioms tensor_sub
#print axioms W0_linearIndependent
#print axioms finrank_W0
#print axioms W0_sum_zero
#print axioms ratio_self_one
#print axioms lemma85_first_lower_pos
#print axioms lemma85_first_lower
#print axioms eval_mulVec
#print axioms kernel_eval_iff_factor
#print axioms stripMatrix_mulVec_apply
#print axioms coeff_eq_zero_of_strip
#print axioms eq_zero_of_strip_short
#print axioms shiftPerm_symm_val
#print axioms interval_coeff
#print axioms interval_deg
#print axioms interval_A
#print axioms interval_B
#print axioms interval_zero
#print axioms next_start
#print axioms strip_zero
#print axioms Fpoly_coeff
#print axioms strip_zero_of_eval
