import U2OriginalThirteenPrivateEquationImagePaysTheFourteenProjectiveCostInTheVerySamePhysicalSenderQuotientDec27
import U2NativeRowsAtOneIndependentArrayHaveTheirLiteralJointParameterBoundWithoutAnAbstractEvaluationMapDec27R5
namespace RectangularH3.Gale
open Module LinearMap Submodule Set Matrix IntermediateField
noncomputable section

/-- No freely supplied projective cost, coefficient field, or auxiliary
evaluation map. If the original rank in the free marking coordinates reaches
the sum of the true sender parameter cost and actual quotient dimension,
the extra dual on this sender is zero. Independence is assumed only over the
original ground field; S, M, v, ell may depend on the chosen marks. -/
theorem u2_a_bad_dual_on_an_original_sender_chosen_after_the_marks_is_zero_once_the_same_original_rows_reach_the_sum_of_its_true_parameter_cost_and_quotient_dimension_dec27
    {K₀ L V I G D H R : Type} [Field K₀] [Field L] [Algebra K₀ L]
    (S:Finset L)(K:IntermediateField K₀ L)(hK:K=IntermediateField.adjoin K₀ (S:Set L))
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype R] {n:ℕ}
    (M:I→V)(w:G→H→V)(v:G→D→K)(J:Set G)
    (act:∀h,h∈J ↔ ∃l,v h l≠0)
    (ell:V→ₗ[K]L)(onM:∀i,ell (M i)=0)(onRaw:∀h l j,ell ((-v h l) • w h j)=0)
    (C:R→Fin n→V)(z:Fin n→L)(hz:AlgebraicIndependent K₀ z)
    (joint:∀i,∑ j,ell (C i j) * z j = 0)
    (rk: S.card + finrank K (V ⧸ (span K (Set.range M) ⊔ span K (Set.range (fun q:J×H => w q.1.val q.2)))) ≤
      Matrix.rank (m:=R) (n:=Fin n) (R:=L) (fun i j => ell (C i j))) : ell=0 := by
  classical
  by_contra bad
  obtain ⟨a,ha,P,hP,field⟩ :=
    u2_the_physical_thirteen_column_annihilator_of_the_original_fixed_sender_and_active_owner_slots_is_reconstructed_with_the_dimension_of_its_exact_fourteen_quotient_minus_one_parameters_dec27 M w v J act ell bad onM onRaw
  let U := S ∪ P
  let F := IntermediateField.adjoin K₀ (U:Set L)
  have incl {t:L} (ht:t∈IntermediateField.adjoin K (P:Set L)):t∈F:=by
    change t∈(IntermediateField.adjoin K (P:Set L)).restrictScalars K₀ at ht
    rw [hK,IntermediateField.adjoin_adjoin_left,←Finset.coe_union] at ht
    exact ht
  let raw : Matrix R (Fin n) L := fun i j => ell (C i j)
  let rows : Matrix R (Fin n) F := fun i j => ⟨raw i j / a,incl (field (C i j))⟩
  have zeros (i:R) : ∑ j,(rows i j : L)*z j=0 := by
    change ∑ j,(ell (C i j)/a) * z j=0
    simp_rw [div_mul_eq_mul_div₀]
    rw [←Finset.sum_div,joint,zero_div]
  have cost := u2_the_unexplained_evaluation_map_is_unnecessary_for_the_joint_rank_bound_on_actual_marked_private_and_shared_receivers_dec27 z hz U rows zeros
  have scaled : rows.map (algebraMap F L) = a⁻¹ • raw := by
    ext i j
    change raw i j / a = a⁻¹ * raw i j
    rw [div_eq_mul_inv,mul_comm]
  change (rows.map (algebraMap F L)).rank ≤ U.card at cost
  rw [scaled,Matrix.rank_smul_of_mem_nonZeroDivisors raw (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero ha))] at cost
  change _ ≤ raw.rank at rk
  have unioncost:U.card≤S.card+P.card:=Finset.card_union_le _ _
  omega
end
end RectangularH3.Gale
