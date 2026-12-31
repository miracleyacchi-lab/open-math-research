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
import DuetU2.Coloring72
import DuetU2.SmallB
import DuetU2.SmallPos
import DuetU2.SmallA
import DuetU2.SmallC
import DuetU2.SmallD
import DuetU2.SmallCore
import DuetU2.Reindex72
import DuetU2.Arith85S
import DuetU2.Lemma85Small
import DuetU2.Lemma85
import DuetU2.TangentLimit
import DuetU2.Lemma733
import DuetU2.Lemma733Q
import DuetU2.GroupLimit
import DuetU2.Receiver
import DuetU2.ReceiverYZ
import DuetU2.GenericReceiver
import DuetU2.Rado
import DuetU2.ABound
import DuetU2.Fill
import DuetU2.JBound
import DuetU2.ReceiverQuot
import DuetU2.GenericReceiver2
import DuetU2.IntBasis
import DuetU2.IntBasisPoint
import DuetU2.GroupMatrix
import DuetU2.IntBasisZ
import DuetU2.IntBasisVec
import DuetU2.GroupEmbed
import DuetU2.GroupEmbed2
import DuetU2.Fam85
import DuetU2.Fam85P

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
#print axioms pos_spec
#print axioms orep_perm
#print axioms pos_unique
#print axioms pos_perm
#print axioms two_le_period
#print axioms col_lt
#print axioms col_three
#print axioms gamC_three
#print axioms scI_some
#print axioms pathCond_scI
#print axioms DeltaC_cube
#print axioms startP_succ
#print axioms startP_ge
#print axioms startP_mono
#print axioms limrel_pow
#print axioms zof_mem
#print axioms zof_inj
#print axioms not_isNum_start
#print axioms isNum_mid
#print axioms cntP_zero
#print axioms cntP_succ
#print axioms cntP_mono
#print axioms cntP_start
#print axioms exists_interval
#print axioms isNum_pred_iff
#print axioms isNum_decomp
#print axioms not_two_nonnum
#print axioms sP_eq
#print axioms sP_cube
#print axioms sP_eval0
#print axioms QP_eval0
#print axioms sP_injective
#print axioms cP_eq
#print axioms cP_low
#print axioms Ee_ge_one
#print axioms Ee_mono
#print axioms Ee_num
#print axioms num_pos
#print axioms FP_eq
#print axioms FPp_eval0
#print axioms Hb_map
#print axioms PbE_eval
#print axioms cP_eval0
#print axioms YP_eval0
#print axioms YP_eval
#print axioms ratio_quartic
#print axioms card_NsetP
#print axioms mem_NsetP
#print axioms VP_eq
#print axioms sum_fin_ite
#print axioms dot_xOf
#print axioms limrel_of_ann
#print axioms wForm_li
#print axioms small_lower
#print axioms divDiff_one
#print axioms small_core
#print axioms finrank_sol72_reindex
#print axioms w0_bound
#print axioms add_div_split
#print axioms mul_div_l
#print axioms bseq_lt
#print axioms u_succ
#print axioms sum_bseq_lt
#print axioms sum_bseq
#print axioms startP_bseq
#print axioms B0_eq
#print axioms floor_le_d
#print axioms exists_zeta
#print axioms family69_pad
#print axioms eigen_fin
#print axioms le_ceil_mul
#print axioms lemma85_small
#print axioms lemma85_second
#print axioms complexSpan_of_range
#print axioms complexSpan_of_limit
#print axioms tanP_pair
#print axioms tanP_pairs
#print axioms tanP_rel
#print axioms complexSpan_of_rangeI
#print axioms complexSpan_of_tanP
#print axioms lemma733_limit
#print axioms ker_PiQ_le
#print axioms span_top_of_quot
#print axioms lemma733_quotK
#print axioms lemma733_quot
#print axioms DP_eval0
#print axioms relTerm_eval0
#print axioms relTerm_eval
#print axioms group_limit
#print axioms PiQ_t3
#print axioms span_top_of_components
#print axioms lim0_wmJ
#print axioms relOK_wmJ
#print axioms receiver_assembly
#print axioms quotMat_mulVec_eq_zero
#print axioms quotMat_surjective
#print axioms PQ_tens
#print axioms PQ_surjective
#print axioms receiver_yz
#print axioms exists_common_span_top
#print axioms span_curry_top
#print axioms span_tens_top
#print axioms evV_jvecP
#print axioms recvColP_span
#print axioms fColP_span
#print axioms receiver_generic
#print axioms finrank_map_mkQ_add
#print axioms map_finset_sup
#print axioms li_sum_of_quot
#print axioms rado_aux
#print axioms rado_linear
#print axioms abound_realized
#print axioms li_pick
#print axioms finrank_sup_of_disjoint
#print axioms fill_slots
#print axioms rowMap_tensor
#print axioms rowMap_injective
#print axioms family69_rowMap
#print axioms finrank_family69_rowMap
#print axioms embL_injective
#print axioms embR_injective
#print axioms range_rowMap_disjoint
#print axioms jsplit_realized
#print axioms ker_PQ_le
#print axioms recv_of_quot
#print axioms cramer_kernel
#print axioms evV_jvecQ
#print axioms recvColQ_span
#print axioms receiver_generic2
#print axioms Xv_cast
#print axioms adj_sum
#print axioms wv_self
#print axioms cfv_self
#print axioms kernel_identity
#print axioms wv_supp
#print axioms cfv_supp
#print axioms intbasis_generic
#print axioms evV_ibY
#print axioms span_block_eq
#print axioms hF_of_basis
#print axioms eval_wv
#print axioms mem_WspAt
#print axioms group_matrix
#print axioms evV_yZ
#print axioms WspAt_wZ
#print axioms intbasisZ_generic
#print axioms CmE_ptZ
#print axioms basisE_ptZ
#print axioms evV_ibY_ptZ
#print axioms evV_yZ_ptZ
#print axioms evV_zZ_ptZ
#print axioms recvSet_mono
#print axioms intbasis_concrete
#print axioms extend_li
#print axioms block_basis
#print axioms concrete_of_vectors
#print axioms intbasis_vectors
#print axioms wext_mem
#print axioms P_jvec_group
#print axioms group_embed
#print axioms group_lower
#print axioms jvec_congr
#print axioms group_embed'
#print axioms fill_top
#print axioms famJ_cc
#print axioms famJ_lin
#print axioms span_famCols
#print axioms rank_of_cols
#print axioms rank_famMat
#print axioms famMat_trunc
#print axioms exists_eval_ne_zero_finset
#print axioms minor_of_genericRankGE
#print axioms denomS_ne_zero
#print axioms eval_coefP
#print axioms colScale_ne_zero
#print axioms eval_famColsP
