import U2TheTrueReceiverGeometryOfTheOriginalUnroundedProjectiveSenderCanBeTransportedFromItsPhysicalOpenPatchAfterShiftingOneJointIndependentArrayInsideItWithoutAnyNewNullstellensatzImportDec26
import U2EveryFiniteOriginalIndependentJointMarkArrayCanBeRelabelledToEveryOtherOverTheSameFixedDataByOneTrueFieldAutomorphismOfAllComplexNumbersDec26
namespace RectangularH3.Backwards107.YearEnd
open Filter Set IntermediateField
open scoped Topology Classical
noncomputable section
/-- Finitely many owners/senders can choose DIFFERENT neighbourhoods and
different base witnesses on the ambient original mark chart. We do not
intersect the open sets. Every one contains an affine image of the *same*
generic table over one common field containing all centres; field-orbit
invariance moves the algebraic successes (not the open sets) back to that
single table, without any continuity claim on field automorphisms. -/
theorem u2_a_single_table_carries_the_successes_from_all_genuine_physical_local_receiver_neighbourhoods_if_the_original_algebraic_tests_are_equivariant_dec27
    {J:Type}[Fintype J]{n:ℕ}(orig:Finset ℂ)(U:J→Set (Fin n→ℂ))(openU:∀j,IsOpen (U j))
    (non:∀j,(U j).Nonempty)(good:J→(Fin n→ℂ)→Prop)(patch:∀j z,z∈U j→good j z)
    (stable:∀(j:J)(F:IntermediateField ℚ ℂ),(∀x∈orig,x∈F)→∀(φ:ℂ≃ₐ[F]ℂ)(x:Fin n→ℂ),
      good j x→good j (φ∘x)):
    ∃F:IntermediateField ℚ ℂ,(∀x∈orig,x∈F) ∧ ∃z:Fin n→ℂ,AlgebraicIndependent F z ∧ ∀j,good j z:=by
  classical
  choose o ho using non
  let data:=orig∪Finset.univ.image (fun u:J×Fin n=>o u.1 u.2)
  let F:=IntermediateField.adjoin ℚ (data:Set ℂ)
  have inOrig(x:ℂ)(hx:x∈orig):x∈F:=IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left _ hx)
  have inF(j:J)(i:Fin n):o j i∈F:=IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩))
  obtain ⟨z,ind⟩:=u2_at_the_same_fixed_actual_finite_complex_marked_data_arbitrarily_many_receiver_coordinates_can_be_selected_simultaneously_algebraically_independent_dec26 data n
  refine ⟨F,inOrig,z,ind,?_⟩
  intro j
  let y(k:ℕ)(i:Fin n):ℂ:=o j i+(1/((k:ℂ)+1))*z i
  have tend:Tendsto y atTop (𝓝 (o j)):=by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [y,zero_mul,add_zero] using (tendsto_const_nhds (x:=o j i)).add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℂ)).mul (tendsto_const_nhds (x:=z i)))
  obtain ⟨k,hit⟩:=(tend.eventually ((openU j).mem_nhds (ho j))).exists
  have den:(k:F)+1≠0:=by exact_mod_cast Nat.succ_ne_zero k
  have shifted:=u2_the_original_independent_marked_coordinates_remain_independent_after_a_literal_invertible_field_affine_dilation_dec26 z ind (fun i=>(⟨o j i,inF j i⟩:F)) (1/((k:F)+1)) (one_div_ne_zero den)
  have yi:AlgebraicIndependent F (y k):=by simpa only [y,map_div₀,map_one,map_add,map_natCast] using shifted
  obtain ⟨φ,act⟩:=RectangularH3.Gale.u2_two_independent_physical_joint_mark_arrays_of_the_same_finite_length_lie_on_one_and_the_same_automorphism_orbit_over_the_given_original_ground_field_dec26 (y k) z yi ind
  have eq:φ∘y k=z:=funext act
  simpa only [eq] using stable j F inOrig φ (y k) (patch j _ hit)
end
end RectangularH3.Backwards107.YearEnd
