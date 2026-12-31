import DuetU2.Degeneration
import DuetU2.Interpolation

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
