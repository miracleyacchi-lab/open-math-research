import DuetU2.Degeneration
import DuetU2.Interpolation
import DuetU2.Generic
import DuetU2.Lemma85First
import DuetU2.Factorization
import DuetU2.LeadingDegree
import DuetU2.Strip
import DuetU2.Orbit
import DuetU2.StripDet
import DuetU2.GoodBeta
import DuetU2.ShiftBasis
import DuetU2.Interp828
import DuetU2.DivDiff828
import DuetU2.StripCarry
import DuetU2.SpanLimit
import DuetU2.Combin85
import DuetU2.Large85A
import DuetU2.Large85B
import DuetU2.Lemma85Large
import DuetU2.Annihilator
import DuetU2.Local72
import DuetU2.Sys72
import DuetU2.Count72
import DuetU2.Main72
import DuetU2.Eta72
import DuetU2.Basis72
import DuetU2.Conc72
import DuetU2.Eigen72
import DuetU2.EigenConc72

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
#print axioms iterate_orderOf
#print axioms minimalPeriod_perm_pos
#print axioms exists_iterate_lt
#print axioms iterate_inj_lt
#print axioms sameCycle_iterate
#print axioms rec_iterate
#print axioms rec_prod_one
#print axioms rec_iterate_eq
#print axioms rec_zero_on_orbit
#print axioms rec_exists
#print axioms strip_apply
#print axioms vecMul_strip_eval_apply
#print axioms vecMul_strip_eq_zero_iff
#print axioms strip_eval_zero
#print axioms det_strip_ne_zero
#print axioms natDegree_strip_le
#print axioms natDegree_det_strip_le
#print axioms rep_mk_sameCycle
#print axioms mk_iterate_rep
#print axioms orbH_pos
#print axioms sum_orbH
#print axioms idx_injective
#print axioms lam_ne_zero
#print axioms betaG_ne_zero
#print axioms prod_orbit
#print axioms orbH_ne_zero
#print axioms lam_rootPt
#print axioms rootPt_ne_zero
#print axioms norm_of_lam
#print axioms idx_eq_of_lam
#print axioms rootPt_injective
#print axioms kernel_iff
#print axioms cG_ne_zero
#print axioms kernel_exists
#print axioms kernel_unique
#print axioms card_rootSet
#print axioms exists_good_beta
#print axioms sum_stripExp
#print axioms strip_rank_complex
#print axioms Pb_coeff
#print axioms Pb_natDegree_le
#print axioms Pb_coeff_top
#print axioms Pb_top
#print axioms X_mul_Pb
#print axioms X_pow_mul_Pb
#print axioms X_pow_mul_Pb_modByMonic_high
#print axioms expand_Pb
#print axioms Pb_coord_unique
#print axioms coeff_extraction
#print axioms H0_monic
#print axioms H0_natDegree
#print axioms mod_degree_lt
#print axioms exists_coord
#print axioms coord_spec
#print axioms coord_eq
#print axioms coord_sum
#print axioms mod_mod
#print axioms interpolate_eq_mod
#print axioms wForm_identity
#print axioms divDiff_eq_geom
#print axioms second_factor
#print axioms strip_fwd
#print axioms strip_penult
#print axioms strip_zero_carry
#print axioms strip_zero_carry_of_eval
#print axioms exists_finrank_span_ge_of_limit
#print axioms le_finrank_span_of_annihilator
#print axioms next_col
#print axioms div_add_ite
#print axioms ceil_eq
#print axioms ddPow_in
#print axioms ddPow_prev_ne
#print axioms ddPow_prev_eq
#print axioms card_covered
#print axioms reindex_sf
#print axioms ord_coeffs
#print axioms dot_tensor
#print axioms sum_ecol
#print axioms width_le_u
#print axioms dPoly_eq
#print axioms dScal_eval_zero
#print axioms cPoly_eval_zero
#print axioms dot_Fpoly
#print axioms ratio_eq_divDiff
#print axioms sum_range_ite_lt
#print axioms sum_ecol_lin
#print axioms large_core
#print axioms lemma85_large
#print axioms finrank_span_add_finrank_ann
#print axioms finrank_ann_le
#print axioms le_finrank_span
#print axioms sum_poly_vrow
#print axioms vrow_zero
#print axioms vrow_zero_unit
#print axioms vrow_unit_li
#print axioms dot_blk
#print axioms sol72_init
#print axioms sol72_mid
#print axioms sol72_link
#print axioms sol72_last
#print axioms rot_val
#print axioms sum_Arow
#print axioms sum_Orow
#print axioms card_Fib
#print axioms nd_injective
#print axioms nd_ne_zero
#print axioms sum_range_ge
#print axioms sum_range_lt
#print axioms sum72_bound
#print axioms fib_zero
#print axioms fib_zero_unit
#print axioms mod_tail
#print axioms mod_head
#print axioms count72
#print axioms mem_sol72_iff
#print axioms finrank_sol72_smul
#print axioms ann_rowsP
#print axioms finrank_sol72_semicont
#print axioms sum_mulRows
#print axioms blkMul_apply
#print axioms blkMul_mul
#print axioms blkMul_one
#print axioms mem_sol72_mulRows
#print axioms finrank_sol72_mulRows
#print axioms OutNP_eval_zero
#print axioms OutNP_eval
#print axioms conc72_bound
#print axioms sum_sc_mul
#print axioms TE_apply
#print axioms TE_eq
#print axioms remS_sc
#print axioms det_Em
#print axioms nd_scI
#print axioms Em_nd
#print axioms sum_crd_Tm
#print axioms mulRows_Arow
#print axioms mulRows_OutN
#print axioms eigen72_bound
