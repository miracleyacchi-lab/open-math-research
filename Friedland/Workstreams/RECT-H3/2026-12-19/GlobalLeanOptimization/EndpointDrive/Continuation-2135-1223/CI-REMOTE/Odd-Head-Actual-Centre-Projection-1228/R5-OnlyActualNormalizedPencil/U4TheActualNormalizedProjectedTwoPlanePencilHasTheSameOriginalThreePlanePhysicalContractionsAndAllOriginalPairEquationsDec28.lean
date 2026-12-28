import U4EveryOriginalProjectedDistinctNonzeroTwoDirectionHasOneCommonBaseFieldChartWithoutAnyAdditionalParameterDec28
import U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28
import U4V24ActualBadStageSavesAnEntireOriginalGroupRowBudgetWithNoAbstractRelationSupplierDec27
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix V24GroupRowsDec27
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open scoped BigOperators Classical
noncomputable section

/-- The original native contraction is a linear map into precisely the
original physical C×B slices. This exact map, not a separately chosen
pencil representation, is quotiented by the actual centre. -/
def actualNativeContractionLinear {E:Type}[Field E]{e B C:ℕ}
 (F:Fin e→Matrix (Fin C) (Fin B) E):(Fin e→E)→ₗ[E]Matrix (Fin C) (Fin B) E where
 toFun:=contraction F
 map_add' u v:=by
   ext i j
   change (∑ d:Fin e,(u d+v d)*F d i j)=(∑ d:Fin e,u d*F d i j)+(∑ d:Fin e,v d*F d i j)
   simp only[add_mul,Finset.sum_add_distrib]
 map_smul' a u:=by
   ext i j
   change (∑ d:Fin e,(a*u d)*F d i j)=a*(∑ d:Fin e,u d*F d i j)
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl;intro d _;ring

theorem original_native_contraction_of_one_coordinate_vector_is_its_exact_same_slice_dec28
 {E:Type}[Field E]{e B C:ℕ}(F:Fin e→Matrix (Fin C) (Fin B) E)(d:Fin e):
 contraction F (Pi.single d 1)=F d := by
 classical
 ext i j
 change (∑k:Fin e,((Pi.single d (1:E) : Fin e→E) k)*F k i j)=F d i j
 rw[Finset.sum_eq_single d]
 · rw[Pi.single_eq_same,one_mul]
 · intro k _ ne;rw[Pi.single_eq_of_ne ne,zero_mul]
 · simp

def projectedOriginalPencil {E:Type}[Field E]{B C:ℕ}
 (F:Fin 3→Matrix (Fin C) (Fin B) E)(p:Fin 3)(l:E):Fin 2→Matrix (Fin C) (Fin B) E:=
 fun d=>if d=0 then F (p.succAbove 0) else F (p.succAbove 1)-l • F (p.succAbove 0)

/-- One pivot and the same common shear: all contractions of the actual
three-dimensional form with one nonzero centre in its kernel factor
through these EXACT two projected slices. All other marks remain the
same physical pairs. -/
theorem the_same_three_plane_form_with_actual_centre_kernel_equals_its_one_projected_two_plane_pencil_on_every_direction_dec28
 {E:Type}[Field E]{B C:ℕ}(F:Fin 3→Matrix (Fin C) (Fin B) E)
 (x:P3 E)(p:Fin 3)(pn:x p≠0)(kill:contraction F x=0)(l:E)(v:P3 E):
 contraction F v=(actualCentreChart x p v 0+l*actualCentreChart x p v 1) • projectedOriginalPencil F p l 0+
   actualCentreChart x p v 1 • projectedOriginalPencil F p l 1 := by
 have eq:=original_physical_contractions_killing_the_one_actual_centre_factor_through_its_two_ratio_chart_dec28
   x p pn (actualNativeContractionLinear F) kill v
 change contraction F v=∑i:Fin 2,actualCentreChart x p v i • contraction F (Pi.single (p.succAbove i) 1) at eq
 rw[Fin.sum_univ_two,original_native_contraction_of_one_coordinate_vector_is_its_exact_same_slice_dec28,
    original_native_contraction_of_one_coordinate_vector_is_its_exact_same_slice_dec28] at eq
 rw[eq]
 have p0:projectedOriginalPencil F p l 0=F (p.succAbove 0):=by
   simp [projectedOriginalPencil]
 have p1:projectedOriginalPencil F p l 1=F (p.succAbove 1)-l • F (p.succAbove 0):=by
   simp [projectedOriginalPencil]
 rw[p0,p1]
 ext j i
 change actualCentreChart x p v 0*F (p.succAbove 0) j i+actualCentreChart x p v 1*F (p.succAbove 1) j i =
   (actualCentreChart x p v 0+l*actualCentreChart x p v 1)*F (p.succAbove 0) j i +
   actualCentreChart x p v 1*(F (p.succAbove 1) j i-l*F (p.succAbove 0) j i)
 ring

theorem the_same_nonzero_three_plane_form_has_true_nonzero_projected_two_plane_slices_dec28
 {E:Type}[Field E]{B C:ℕ}(F:Fin 3→Matrix (Fin C) (Fin B) E)
 (x:P3 E)(p:Fin 3)(pn:x p≠0)(kill:contraction F x=0)(l:E)(live:F≠0):
 projectedOriginalPencil F p l≠0 := by
 intro zero
 apply live
 funext d
 rw[←original_native_contraction_of_one_coordinate_vector_is_its_exact_same_slice_dec28 F d,
   the_same_three_plane_form_with_actual_centre_kernel_equals_its_one_projected_two_plane_pencil_on_every_direction_dec28 F x p pn kill l]
 rw[zero]
 simp

/-- The exact actual bilinear pairing on the original axes is linear in
the actual matrix coefficients. Therefore every diagonal and every owned
arm descends to the same quotient and common shear. -/
def physicalPairLinear {E B C:Type}[Field E][Fintype B][Fintype C]
 (y:B→E)(z:C→E):Matrix C B E→ₗ[E]E where
 toFun:=fun A=>actualPair A y z
 map_add' A B:=by
   unfold actualPair
   simp only[Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
 map_smul' a A:=by
   change actualPair (a • A) y z = a*actualPair A y z
   unfold actualPair
   simp only[Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro i _
   apply Finset.sum_congr rfl;intro j _;ring

theorem every_original_matrix_pair_contraction_is_the_same_actual_dot_three_on_the_original_three_slices_dec28
 {E:Type}[Field E]{B C:ℕ}(F:Fin 3→Matrix (Fin C) (Fin B) E)(v:P3 E)
 (y:Fin B→E)(z:Fin C→E):
 actualPair (contraction F v) y z=dot3 v (fun d=>actualPair (F d) y z) := by
 have eq:contraction F v=∑d:Fin 3,v d • F d:=by
   ext j i
   change (∑d:Fin 3,v d*F d j i)=(∑d:Fin 3,v d • F d) j i
   exact (Matrix.sum_apply j i Finset.univ (fun d:Fin 3=>v d • F d)).symm
 change physicalPairLinear y z (contraction F v)=_
 rw[eq,map_sum]
 simp only[map_smul,smul_eq_mul]
 have e(d:Fin 3):physicalPairLinear y z (F d)=actualPair (F d) y z:=rfl
 simp only[e,Fin.sum_univ_three,dot3]

theorem all_same_original_pair_diagonals_survive_in_the_actual_projected_two_plane_pencil_dec28
 {E:Type}[Field E]{B C:ℕ}(F:Fin 3→Matrix (Fin C) (Fin B) E)(p:Fin 3)(l:E)
 (y:Fin B→E)(z:Fin C→E)(diag:∀d,actualPair (F d) y z=0):
 ∀d,actualPair (projectedOriginalPencil F p l d) y z=0 := by
 intro d
 change physicalPairLinear y z (projectedOriginalPencil F p l d)=0
 by_cases hd:d=0
 · have value:projectedOriginalPencil F p l d=F (p.succAbove 0):=by simp [projectedOriginalPencil,hd]
   rw[value]
   exact diag (p.succAbove 0)
 · have value:projectedOriginalPencil F p l d=F (p.succAbove 1)-l • F (p.succAbove 0):=by simp [projectedOriginalPencil,hd]
   rw[value,map_sub,map_smul]
   change actualPair (F (p.succAbove 1)) y z-l*actualPair (F (p.succAbove 0)) y z=0
   rw[diag,diag,mul_zero,sub_zero]

/-- Exactly the same original arm at any selected surviving direction:
a zero three-plane contraction becomes a zero projected physical arm
in that true direction's normalized slope. No row loss or new marked
coordinates are introduced. -/
theorem every_actual_selected_projected_owner_arm_is_the_same_original_three_plane_arm_at_its_true_normalized_slope_dec28
 {E:Type}[Field E]{B C:ℕ}(F:Fin 3→Matrix (Fin C) (Fin B) E)
 (x:P3 E)(p:Fin 3)(pn:x p≠0)(kill:contraction F x=0)(l:E)(v:P3 E)
 (nz:actualCentreChart x p v 0+l*actualCentreChart x p v 1≠0)
 (y:Fin B→E)(z:Fin C→E)(arm:dot3 v (fun d=>actualPair (F d) y z)=0):
 actualPair (projectedOriginalPencil F p l 0) y z+
   actualSlope l (actualCentreChart x p v)*actualPair (projectedOriginalPencil F p l 1) y z=0 := by
 let w:=actualCentreChart x p v
 let G:=projectedOriginalPencil F p l
 have e:contraction F v=(w 0+l*w 1) • (G 0+actualSlope l w • G 1):=by
   rw[the_same_three_plane_form_with_actual_centre_kernel_equals_its_one_projected_two_plane_pencil_on_every_direction_dec28 F x p pn kill l]
   change (w 0+l*w 1) • G 0+w 1 • G 1=(w 0+l*w 1) • (G 0+actualSlope l w • G 1)
   have mul:(w 0+l*w 1)*actualSlope l w=w 1:=by unfold actualSlope;rw[mul_comm,div_mul_cancel₀ _ nz]
   rw[smul_add,smul_smul,mul]
 have h:physicalPairLinear y z (contraction F v)=0:=
   (every_original_matrix_pair_contraction_is_the_same_actual_dot_three_on_the_original_three_slices_dec28 F v y z).trans arm
 rw[e,map_smul,map_add,map_smul] at h
 change (w 0+l*w 1)*(actualPair (G 0) y z+actualSlope l w*actualPair (G 1) y z)=0 at h
 exact (mul_eq_zero.mp h).resolve_left nz
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
