import CanonicalU2OnlyTheNewUnroundedNativeScalar661OriginalCriticalMarkedGridFromBothTruePhysicalChartsDec26Part4
import U2TheActualUnroundedTwelveOverComplexNumbersPaysTheSameSenderFieldQuotientOfTheBadAdditionalReceiverDec27ReusedFusedPhysicalParentsR5ExactDetMapR6
namespace RectangularH3.Gale
open Module Matrix IntermediateField LinearMap Submodule Set
noncomputable section

/-- Actual M columns and all true T_j columns of the killed additional
receivers, over the post-mark field K. The complex extension is the exact
W+T_J of the original (12), with the *same* indices. -/
theorem u2_the_original_complex_unrounded_twelve_on_a_physical_sender_and_its_killed_receiver_owners_consumes_the_actual_post_mark_matrix_without_any_rank_liftingassumption_dec27
    {K I G D:Type}[Field K][Algebra K ℂ][Fintype I][Fintype G][Fintype D]{E m d:ℕ}
    (M:I→Fin E→K)(w:G→D→Fin E→K)(J:Finset G)
    (ell:(Fin E→K)→ₗ[K]ℂ)(bad:ell≠0)(onM:∀i,ell (M i)=0)
    (onJ:∀g∈J,∀h,ell (w g h)=0)
    (twelve:min E (J.card*d+m)≤finrank ℂ ↑(J.sup (fun g=>span ℂ (Set.range (fun h e=>algebraMap K ℂ (w g h e)))) ⊔ span ℂ (Set.range (fun i e=>algebraMap K ℂ (M i e))))):
    let X:=span K (Set.range M) ⊔ span K (Set.range (fun q:(↥J)×D=>w q.1.val q.2))
    finrank K ((Fin E→K)⧸X)+J.card*d+m≤E:=by
  classical
  let u(q:(↥J)×D):Fin E→K:=w q.1.val q.2
  let col:=Sum.elim M u
  let A:Matrix (Fin E) (I⊕(↥J)×D) K:=fun i p=>col p i
  let wC(g:G)(h:D)(e:Fin E):ℂ:=algebraMap K ℂ (w g h e)
  let MC(i:I)(e:Fin E):ℂ:=algebraMap K ℂ (M i e)
  let TC(q:(↥J)×D):Fin E→ℂ:=wC q.1.val q.2
  have complexCols:(A.map (algebraMap K ℂ)).col=Sum.elim MC TC:=by
    funext p i;cases p <;> rfl
  have realCols:A.col=Sum.elim M u:=rfl
  let T:=fun g=>span ℂ (Set.range (wC g))
  have actual:J.sup T=span ℂ (Set.range TC):=u2_true_sup_of_each_physical_receiver_on_a_finite_set_is_the_span_of_the_original_rectangular_rows_dec26 J wC
  have raw:min E (J.card*d+m)≤(A.map (algebraMap K ℂ)).rank:=by
    rw [Matrix.rank_eq_finrank_span_cols,complexCols,Sum.elim_range,Submodule.span_union,←actual,sup_comm]
    exact twelve
  have vanish:∀p,ell (A.col p)=0:=by rintro (i|⟨h,z⟩);exact onM i;exact onJ h.val h.property z
  have pay:=u2_the_literal_unrounded_complex_twelve_forces_the_exact_unsaturated_post_mark_field_budget_of_a_nonzero_additional_receiver_dual_dec27 A ell bad vanish raw
  rw [realCols,Sum.elim_range,Submodule.span_union] at pay
  exact pay
end
end RectangularH3.Gale
