import U2EveryCertifiedFinitePivotLeftInverseOnOneTrueIntegerMarkedCircuitSuppliesTheSameComplexInverseAndTheSameNormalizedMarkedColumnsAtAllFurtherSenderAndReceiverReductionsDec27
import U2AtAnyGenuineMarkedSenderAndReceiverTwoFreeCoordinatesAndThreeActualTwoByTwoMinorsExcludeEveryNonzeroProjectivePairOverTheWholeFieldWithoutEnumeratingOneDirectionDec27MatrixTypeR2
namespace RectangularH3.Gale.GenuineMarkedGoodReductionDec27
open Matrix RectangularH3.Gale.OriginalPureTwoDec27
open scoped BigOperators
noncomputable section
def actualThreeCleared {S A B:Type}[CommRing S](U V:A×B→S)
 (a b:Fin 3→A)(c d:Fin 3→B):Matrix (Fin 3) (Fin 3) S:= fun i=>![
 U (a i,c i)*U (b i,d i)-U (a i,d i)*U (b i,c i),
 U (a i,c i)*V (b i,d i)+V (a i,c i)*U (b i,d i)-
 U (a i,d i)*V (b i,c i)-V (a i,d i)*U (b i,c i),
 V (a i,c i)*V (b i,d i)-V (a i,d i)*V (b i,c i)]
theorem all_three_true_projective_quadrics_commute_with_any_common_original_marked_ring_realization
 {S T A B:Type}[CommRing S][CommRing T](φ:S→+*T)(U V:A×B→S)
 (a b:Fin 3→A)(c d:Fin 3→B):
 φ.mapMatrix (actualThreeCleared U V a b c d)=actualThreeCleared (φ∘U) (φ∘V) a b c d:=by
 ext i j
 fin_cases j <;> simp [actualThreeCleared,RingHom.mapMatrix_apply,Function.comp_def]
/-- The supplied first equality is an equality in the genuine joint
original circuit (not a finite congruence promoted to an equality).
The only remaining postmark minor is computed in the residue field.
The conclusion is for ALL vectors over K, including transcendental
complex vectors, not just the finite sample or rational directions. -/
theorem one_genuine_common_integral_two_free_row_chart_and_one_true_reduced_quadratic_minor_exclude_all_projective_directions_over_the_original_characteristic_zero_field
 {K k A B I:Type}[Field K][CharZero K][Field k][Fintype A][Fintype B][Fintype I]
 [DecidableEq A][DecidableEq B]
 (F:Matrix I (A×B) (markedPivotRing K k))(L:Matrix (A×B) I (markedPivotRing K k))
 (U V:A×B→markedPivotRing K k)(f g:A×B)
 (rows:∀i j,(L*F) i j+(if j=f then U i else 0)+(if j=g then V i else 0)=if i=j then 1 else 0)
 (a b:Fin 3→A)(c d:Fin 3→B)
 (J:Matrix (Fin 3) (Fin 3) k)
 (small:J*(secondMarked K k).mapMatrix (actualThreeCleared U V a b c d)=1):
 ∀l:A→K,∀z:B→K,(F.map (firstMarked K k)).mulVec (fun v=>l v.1*z v.2)=0→l=0 ∨ z=0:=by
 classical
 let φ:=firstMarked K k
 obtain ⟨N,_,_,_,lk,_⟩:=a_finite_witness_for_a_fixed_marked_pivot_left_inverse_already_restores_the_same_inverse_for_both_realizations (actualThreeCleared U V a b c d) J small
 have r(i j:A×B):
   ((L.map φ)*(F.map φ)) i j + (if j=f then (φ∘U) i else 0) +
   (if j=g then (φ∘V) i else 0) = if i=j then 1 else 0:=by
  have eq:=congrArg φ (rows i j)
  simpa [Matrix.mul_apply,Function.comp_def,apply_ite φ,map_sum] using eq
 apply no_original_pure_nonzero_pair_of_full_three_quadrics_on_the_whole_true_two_coordinate_kernel
   (F.map φ) (L.map φ) (φ∘U) (φ∘V) f g r a b c d (φ.mapMatrix N)
 change φ.mapMatrix N*actualThreeCleared (φ∘U) (φ∘V) a b c d=1
 rw [←all_three_true_projective_quadrics_commute_with_any_common_original_marked_ring_realization]
 exact lk
end
end RectangularH3.Gale.GenuineMarkedGoodReductionDec27
