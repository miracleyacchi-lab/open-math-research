import U4OriginalEveryIndependentMarkedPairArrayInAnyComplexExtensionExcludesAllTrueLowMatrixRanksDec27
import U4V24ActualBadStageSavesAnEntireOriginalGroupRowBudgetWithNoAbstractRelationSupplierDec27
namespace RectangularH3.PaperPencil
open Matrix MvPolynomial
open V24GroupRowsDec27
open scoped BigOperators
noncomputable section

/-- Original nonzero-contraction condition on one fixed local form.
All its basis contractions annihilate all actual original marked pairs.
One shared algebraically independent mark array excludes low rank for
EVERY other nonzero contraction, not just selected directions. -/
theorem v24_true_local_form_with_no_first_direction_kernel_has_the_same_uniform_rank_on_every_nonzero_contraction_dec27
   {E:Type}[Field E][Algebra ℂ E]{B C r e h:ℕ}
   (hb:0<B)(hc:0<C)(hB:h≤B)(hC:h≤C)(budget:h*(B+C-h)≤r)
   (marks:PaperPairOnly2135 B C r→E)(ind:AlgebraicIndependent ℂ marks)
   (F:Fin e→Matrix (Fin C) (Fin B) E)
   (diag:∀ k:Fin r,∀ t:Fin e,
       (∑j:Fin C,(F t).mulVec (fun i=>marks (.inl (k,i))) j*marks (.inr (k,j)))=0)
   (noKernel:∀ ξ:Fin e→E,ξ≠0→contraction F ξ≠0):
   ∀ ξ:Fin e→E,ξ≠0→h+1≤(contraction F ξ).rank := by
  intro ξ nonzero
  by_contra! deficient
  have rk:(contraction F ξ)ᵀ.rank≤h:=by rw [Matrix.rank_transpose];omega
  have pair (k:Fin r):
      (∑ j:Fin C,(∑ i:Fin B,(contraction F ξ)ᵀ i j*marks (.inl (k,i)))*marks (.inr (k,j)))=0:=by
    change (∑ j:Fin C,(contraction F ξ).mulVec (fun i=>marks (.inl (k,i))) j*marks (.inr (k,j)))=0
    simp_rw [contracted_row_dec27,Finset.sum_mul]
    rw [Finset.sum_comm]
    have eq: ∑ t:Fin e,∑ j:Fin C, ξ t*(F t).mulVec (fun i=>marks (.inl (k,i))) j*marks (.inr (k,j)) =
      ∑ t:Fin e,ξ t*(∑j:Fin C,(F t).mulVec (fun i=>marks (.inl (k,i))) j*marks (.inr (k,j))) := by
        apply Finset.sum_congr rfl;intro t _
        simp only [Finset.mul_sum,mul_assoc]
    rw [eq];simp [diag]
  have z:=v24_original_all_independent_pairs_exclude_every_actual_matrix_of_rank_at_most_h_in_every_complex_extension_dec27
      hb hc hB hC budget marks ind _ rk pair
  have zz:contraction F ξ=0:=by
    have e:=congrArg Matrix.transpose z
    simpa only [Matrix.transpose_transpose,Matrix.transpose_zero] using e
  exact noKernel ξ nonzero zz

#print axioms v24_true_local_form_with_no_first_direction_kernel_has_the_same_uniform_rank_on_every_nonzero_contraction_dec27
end
end RectangularH3.PaperPencil
