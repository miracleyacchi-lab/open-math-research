import U2EveryOwnerOfTheSameOriginalAdditionalReceiverAndEveryPostMarkSenderAtPaper661NoPrivateDec27WithSameRealR3AdditionalRowsDec27RealTypedMarkEmbeddingR6
import U2TheNativeBankBeforeAnyOriginalSenderOrReceiverChoiceGivesTheActualUnroundedTwelveAndACompleteQuotientBasisOnEitherActualPhysicalChartDec26
namespace RectangularH3.Gale
open Module Submodule Set IntermediateField
open scoped BigOperators
noncomputable section
/-- One actual full-spark bank, unchanged for all senders and all bad
functionals.  In the no-private-row arm this consumes (12) internally and
requires neither an equation-rank hypothesis nor a receiver subspace budget.
The base K0 and the shared generic coordinates are before the sender. -/
theorem u2_the_actual_postmark_no_private_equations_have_no_nonzero_additional_functional_on_either_original_fullspark_owner_chart_dec27
    {K₀:Type}[Field K₀][Algebra K₀ ℂ]{b E m d H u t s:ℕ}
    (hu:H=d+u)(dp:2≤d)(up:2≤u)(mass:E=m*d+s)(fill:s≤m)(fit:t≤m-s+1)
    (z:(Fin m×Fin d)×Fin H→ℂ)(hz:AlgebraicIndependent K₀ z)
    (S:Finset ℂ)(K:IntermediateField K₀ ℂ)(hk:K=adjoin K₀ (S:Set ℂ))(cost:S.card+1≤t)
    (lab:(Fin (m+1)⊕Fin m)↪Fin b)(wK:Fin b×Fin H→Fin E→K)
    (M:Fin (m+1)→Fin E→K)
    (ell:(Fin E→K)→ₗ[K]ℂ)(onM:∀i,ell (M i)=0)
    (marks:∀g l,∑h,ell (wK (lab (.inr g),h))*z ((g,l),h)=0):
    let w:Fin b×Fin H→Fin E→ℂ:=fun q e=>(wK q e:ℂ)
    let MC:Fin (m+1)→Fin E→ℂ:=fun i e=>(M i e:ℂ)
    let A:=fun (i:Fin (m+1))(y:Fin d)=>w (lab (.inl i),Fin.castLEEmb (show d≤H by omega) y)
    (∀n,n≤finrank ℂ (Fin E→ℂ)→∀p:Fin n↪Fin b×Fin H,LinearIndependent ℂ (w∘p))→
    (∀i,MC i∈span ℂ (Set.range (A i)))→(∑i,MC i)=0→MC≠0→ell=0:=by
  classical
  intro w MC A live bel rel nz
  have e0:finrank ℂ (Fin E→ℂ)=E:=by simp
  have dh:d≤H:=by omega
  have reserve:m*d≤finrank ℂ (Fin E→ℂ):=by rw [e0];omega
  have deleted(i:Fin (m+1)):LinearIndependent ℂ (fun jk:Fin m×Fin d=>A (i.succAbove jk.1) jk.2):=by
    let p:Fin m×Fin d↪Fin b×Fin H:=⟨fun jk=>(lab (.inl (i.succAbove jk.1)),Fin.castLEEmb dh jk.2),by
      intro z z' h;apply Prod.ext
      · exact Fin.succAbove_right_injective (Sum.inl.inj (lab.injective (congrArg Prod.fst h)))
      · exact (Fin.castLEEmb dh).injective (congrArg Prod.snd h)⟩
    exact u2_arbitrary_finite_joint_subroster_of_a_true_flat_full_spark_physical_bank_is_independent_up_to_its_actual_capacity_dec26 w live p
      (by simpa only [Fintype.card_prod,Fintype.card_fin] using reserve)
  obtain ⟨_,_,rankM⟩:=u2_at_arbitrary_native_sender_defect_every_nonzero_actual_relation_has_all_components_nonzero_and_exactly_the_original_m_dimensional_span_dec26 A deleted MC bel rel nz
  let T:=fun i:Fin m=>span ℂ (Set.range (fun y:Fin H=>w (lab (.inr i),y)))
  have gener:=u2_actual_full_spark_physical_pivot_supplies_the_mixed_joint_intersection_and_full_receiver_dimensions_of_unrounded_twelve_without_a_grassmannian_hypothesis_dec26 dh lab w live
  apply u2_at_an_arbitrary_post_mark_native_sender_every_single_additional_owner_is_detected_on_one_unchanged_independent_table_from_the_actual_complex_twelve_dec27 z hz S K hk M (fun g h=>wK (lab (.inr g),h)) ell onM marks cost fill fit
  intro J
  have raw:=u2_real_unrounded_twelve_uses_only_one_actual_mixed_independence_test_per_receiver_subset_on_the_original_same_sender_pivot_dec26 dp up reserve A MC deleted bel rel nz T
    (by simpa only [hu] using gener.1) (by simpa only [hu] using gener.2) J
  rw [e0,rankM] at raw
  exact raw
end
end RectangularH3.Gale
