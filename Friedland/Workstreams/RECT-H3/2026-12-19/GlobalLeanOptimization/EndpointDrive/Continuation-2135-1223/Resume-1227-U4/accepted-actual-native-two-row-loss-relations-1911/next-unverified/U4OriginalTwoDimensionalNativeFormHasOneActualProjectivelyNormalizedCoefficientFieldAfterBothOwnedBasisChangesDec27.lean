import U4ActualTwoDimensionalOriginalOwnerNormalizesOneExactNonzeroFreeCellForTrueSharedProjectiveParameterCountDec27
import OnlyTheAlreadyCountedActualFreeCoordinatesAreNeededForAllCoefficientsOfTheVerySameTwoDimensionalMarkedFormByProjectionDec27
import AProjectivelyNormalizedTwoDimensionalFormUsesNoNewCoefficientAfterTheActualInternalYAndZBasesAreInvertedOverTheOriginalFieldDec27
namespace RectangularH3.PaperPencil
open Matrix IntermediateField V24TwoInternalDec27 V24NativeInternalFrameDec27
open scoped BigOperators Classical Matrix
noncomputable section

/-- Direct composition of independently proved owner free-read,
projective normalization, coefficient-field projection, and original
two-axis inverse transports. The actual ambient form uses exactly the
same internal coefficient field and the same one normalization.
The coordinate frame has already been supplied from actual owned marks;
this does not assert its existence for an unrelated form. -/
theorem v24_original_two_dimensional_candidate_has_only_its_native_projective_free_cells_over_the_true_internal_field_dec27
  {K E:Type}[Field K][Field E][Algebra K E][CharZero E]
  {g m n:ℕ}{sz:Fin g→ℕ}
  (Y:Matrix (AAxis g sz m) (AAxis g sz m) K)
  (Z:Matrix (AAxis g sz n) (AAxis g sz n) K)
  (hy:Y.det≠0)(hz:Z.det≠0)
  (F:Fin 2→Matrix (AAxis g sz m) (AAxis g sz n) E)
  (gnz:((fun i=>((algebraMap K E).mapMatrix Y).transpose * F i * (algebraMap K E).mapMatrix Z):Tensor E g sz m n)≠0)
  (ok:OwnerConditions (fun i=>((algebraMap K E).mapMatrix Y).transpose * F i * (algebraMap K E).mapMatrix Z)) :
  ∃ α:E,α≠0 ∧ ∃ P:Finset E,
     P.card+1≤Fintype.card (Free g sz m n) ∧
     ∀ t i j,F t i j/α∈IntermediateField.adjoin K (P:Set E) := by
  classical
  let φ:=algebraMap K E
  let G:Tensor E g sz m n:=fun i=>(φ.mapMatrix Y).transpose * F i * φ.mapMatrix Z
  obtain ⟨α,anz,P,pcard,owner,read⟩:=actual_two_dimensional_owner_form_has_a_nonzero_free_cell_and_normalized_native_free_minus_one_parameters_dec27
    (K:=K) G ok gnz
  let T:=IntermediateField.adjoin K (P:Set E)
  have all:=every_coordinate_of_the_genuine_two_dimensional_owner_form_belongs_to_the_same_intermediate_field_as_its_free_reads
    T (fun t i j=>G t i j/α) owner read
  refine ⟨α,anz,P,pcard,?_⟩
  intro t
  exact reverting_both_actual_internal_basis_changes_spends_zero_extra_parameters_even_after_projective_normalization
    T Y Z hy hz (F t) α (fun i j=>all t i j)
end
end RectangularH3.PaperPencil
