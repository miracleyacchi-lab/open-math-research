import U2EveryPhysicalLocalReceiverPatchDefinedOverTheSameOriginalFiniteDataCanBeConsumedAtOneGenericSharedMarkPointWithoutIntersectingArbitraryOpenSetsDec27
import Mathlib.Algebra.MvPolynomial.Eval
namespace RectangularH3.Backwards107.YearEnd
open MvPolynomial IntermediateField Set
noncomputable section
/-- Encode the original field constants as marked, immutable input
coordinates. The other two sets of variables are the actual free marking
coordinates and the nonzero, *postmark* sender coordinates. A projective
failure means that all polynomials vanish at exactly the same pair.
It includes (13) and (14) after choosing the minor chart. -/
def u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 {D X Y I:Type}
 (P:I→MvPolynomial (D⊕(X⊕Y)) ℚ)(orig:D→ℂ)(x:X→ℂ):Prop:=
 ∀y:Y→ℂ,(∃j,y j≠0)→¬(∀i,MvPolynomial.aeval (Sum.elim orig (Sum.elim x y)) (P i)=0)
/-- In particular no arbitrary equivariance hypothesis or continuity of
the field automorphism is required to transport the actual polynomial
direction test. All constants really are fixed on the same base field. -/
theorem u2_the_actual_common_nonzero_direction_failure_of_the_real_private_and_shared_polynomial_system_is_invariant_on_the_orbit_of_the_mark_table_over_its_fixed_inputs_dec27
 {D X Y I:Type}(P:I→MvPolynomial (D⊕(X⊕Y)) ℚ)(orig:D→ℂ)
 (F:IntermediateField ℚ ℂ)(fixed:∀i,orig i∈F)(φ:ℂ≃ₐ[F]ℂ)(x:X→ℂ):
 u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 P orig x →
 u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 P orig (φ∘x):=by
 intro good y ny bad
 let y':=φ.symm∘y
 have ny':∃j,y' j≠0:=by
  obtain ⟨j,h⟩:=ny
  exact ⟨j,fun e=>h (φ.symm.injective (e.trans (map_zero φ.symm).symm))⟩
 apply good y' ny'
 intro i
 apply φ.injective
 rw [map_zero]
 let φQ:=φ.toAlgHom.restrictScalars ℚ
 let marks:=Sum.elim orig (Sum.elim x y')
 have eq:(fun k=>φQ (marks k))=Sum.elim orig (Sum.elim (φ∘x) y):=by
  funext k;rcases k with k|k
  · exact φ.commutes (⟨orig k,fixed k⟩:F)
  · rcases k with k|k
    · rfl
    · exact φ.apply_symm_apply _
 change φQ (MvPolynomial.aeval marks (P i))=0
 rw [MvPolynomial.comp_aeval_apply,eq]
 exact bad i
/-- Local chart witnesses may use different centers. No nonempty-open
intersection principle is asserted: only the algebraic tests are
transported to ONE physical generic array. The private marking positions
can be repeated literally across every extra receiver by sharing x. -/
theorem u2_all_original_fin15_projective_equation_systems_on_selected_receiver_patches_hold_at_one_shared_mark_table_without_any_supplied_automorphism_invariance_dec27
 {J D Y I:Type}[Fintype J][Fintype D]{n:ℕ}
 (P:J→I→MvPolynomial (D⊕(Fin n⊕Y)) ℚ)(orig:D→ℂ)
 (U:J→Set (Fin n→ℂ))(op:∀j,IsOpen (U j))(non:∀j,(U j).Nonempty)
 (patch:∀j x,x∈U j→u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 (P j) orig x):
 ∃F:IntermediateField ℚ ℂ,(∀i,orig i∈F) ∧ ∃z:Fin n→ℂ,AlgebraicIndependent F z ∧
  ∀j,u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 (P j) orig z:=by
 classical
 let data:=Finset.univ.image orig
 have mem(i):orig i∈data:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
 obtain ⟨F,fixed,z,ind,all0⟩:=u2_a_single_table_carries_the_successes_from_all_genuine_physical_local_receiver_neighbourhoods_if_the_original_algebraic_tests_are_equivariant_dec27 data U op non
    (fun j x=>u2_no_common_original_aftermark_nonzero_sender_on_real_polynomial_patch_dec27 (P j) orig x) patch
    (fun j F incl φ x=>u2_the_actual_common_nonzero_direction_failure_of_the_real_private_and_shared_polynomial_system_is_invariant_on_the_orbit_of_the_mark_table_over_its_fixed_inputs_dec27 (P j) orig F (fun i=>incl _ (mem i)) φ x)
 exact ⟨F,fun i=>fixed _ (mem i),z,ind,all0⟩
end
end RectangularH3.Backwards107.YearEnd
