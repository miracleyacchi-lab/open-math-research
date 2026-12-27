import U4V24OriginalTwoBranchesPermitTwoMoreUniformContractionRanksForTheCoarseTrueGroupLossDec27
open RectangularH3.PaperPencil
example {a b L E r : ℕ} (a4:4≤a)(ab:a≤b)(ell:L=a+b-2)
 (large:60*L≤E)(er:E≤r):let G:=E/(3*L);(2*G+2)*(a+b)<r :=
 v24_first_branch_two_more_original_contraction_ranks_fit_the_old_product_chart_dec27 a4 ab ell large er
example {a b L E r G : ℕ} (a4:4≤a)(ab:a≤b)(ell:L=a+b-2)
 (er:E≤r)(total:E+r=a*b)(pay:2*G*L≤E):2*G+2≤a :=
 v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27 a4 ab ell er total pay
example {a b L E r : ℕ} (a4:4≤a)(ab:a≤b)(ell:L=a+b-2)
 (large:110*L≤E)(sq:11*L*L*L≤4*E*E)(er:E≤r)(total:E+r=a*b) :
 let G:=E/(2*L);let h:=2*G+2;h≤a ∧ h≤b ∧ h*(a+b-h)≤r :=
 v24_second_branch_two_more_original_contraction_ranks_fit_the_sharp_projective_chart_dec27 a4 ab ell large sq er total
#print axioms v24_first_branch_two_more_original_contraction_ranks_fit_the_old_product_chart_dec27
#print axioms v24_both_branches_stronger_rank_index_is_still_within_the_native_axes_dec27
#print axioms v24_second_branch_two_more_original_contraction_ranks_fit_the_sharp_projective_chart_dec27
