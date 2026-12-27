import U4V24EveryActualReceiverVectorNeedsOnlyTheTrueComplementOfAllJointlyIndependentGoodStageRowsDec27
namespace RectangularH3.PaperPencil.V24GroupRowsDec27
open Matrix
open scoped BigOperators Classical
noncomputable section

/-- Each original group receiver row is a true bilinear diagonal in every
first direction, or one cross bilinear reading in the fixed distinguished
direction. No extra source/receiver geometry is substituted. -/
theorem original_rows_follow_from_the_same_all_direction_diagonal_and_single_direction_cross_dec27
   {E:Type}[Field E]{e B C g:ℕ}(he:0<e)
   (F:Fin e→Matrix (Fin C) (Fin B) E)
   (Y:Fin g→Fin B→E)(Z:Fin g→Fin C→E)
   (diag:∀ i t,(∑ u:Fin C,(F t).mulVec (Y i) u*Z i u)=0)
   (cross:∀i j,i≠j→(∑u:Fin C,(F ⟨0,he⟩).mulVec (Y j) u*Z i u)=0):
   ∀i,(actualRowMatrix he F Y i).mulVec (Z i)=0 := by
  classical
  intro i
  funext h
  rcases h with ⟨j,t⟩
  change (∑ u:Fin C,rowVector he F Y i j t u*Z i u)=0
  by_cases own:i=j
  · subst j
    have idx:t.val<e:=by have h:=t.isLt;rw [own_rows_dec27 he] at h;exact h
    simpa [rowVector] using diag i ⟨t.val,idx⟩
  · simpa [rowVector,own] using cross i j own

/-- The very same diagonal/cross bilinear value is divided by the SINGLE
actual projective normalizing scalar. Thus zero constraints are retained
on the normalized native coefficient form. -/
theorem original_pair_value_of_the_normalized_candidate_is_exactly_the_same_native_value_divided_by_the_scalar_dec27
   {E:Type}[Field E]{B C:ℕ}
   (A:Matrix (Fin C) (Fin B) E)(Y:Fin B→E)(Z:Fin C→E)(α:E):
   (∑u:Fin C,((fun i j=>A i j/α):Matrix (Fin C) (Fin B) E).mulVec Y u*Z u)=
      (∑u:Fin C,A.mulVec Y u*Z u)/α := by
  simp only [Matrix.mulVec,dotProduct,div_mul_eq_mul_div,←Finset.sum_div]

/-- Scaling the original candidate's coefficient slices by one nonzero
scalar leaves all nonzero contractions at their actual original rank,
so no projective parameter is charged a second time. -/
theorem original_contraction_rank_is_unchanged_by_the_one_true_nonzero_projective_normalization_dec27
    {E:Type}[Field E]{e B C:ℕ}
    (F:Fin e→Matrix (Fin C) (Fin B) E)(xi:Fin e→E)(α:E)(ane:α≠0):
    (contraction (fun t i j=>F t i j/α) xi).rank=(contraction F xi).rank := by
  classical
  have eq:contraction (fun t i j=>F t i j/α) xi=α⁻¹ • contraction F xi:=by
    ext i j
    change (∑ t:Fin e,xi t*(F t i j/α))=α⁻¹*(∑ t:Fin e,xi t*F t i j)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [div_eq_mul_inv]
    ring
  rw [eq]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr (inv_ne_zero ane))

#print axioms original_rows_follow_from_the_same_all_direction_diagonal_and_single_direction_cross_dec27
#print axioms original_pair_value_of_the_normalized_candidate_is_exactly_the_same_native_value_divided_by_the_scalar_dec27
#print axioms original_contraction_rank_is_unchanged_by_the_one_true_nonzero_projective_normalization_dec27
end
end RectangularH3.PaperPencil.V24GroupRowsDec27
