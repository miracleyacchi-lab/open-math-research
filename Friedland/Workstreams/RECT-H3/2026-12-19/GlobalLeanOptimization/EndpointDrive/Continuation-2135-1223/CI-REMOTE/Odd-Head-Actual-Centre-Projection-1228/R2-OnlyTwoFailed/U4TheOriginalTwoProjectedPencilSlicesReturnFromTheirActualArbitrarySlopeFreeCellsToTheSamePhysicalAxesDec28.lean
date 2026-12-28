import U4TheActualProjectedTwoHeadWithArbitraryDistinctSlopesPaysItsOwnExactSingletonFreeCellsAndNoOtherCoordinatesDec28
import U4OriginalThreeHeadActualPhysicalTensorArmSpaceEmbedsInTheSameNormalizedOwnerSpaceDec28
import AProjectivelyNormalizedTwoDimensionalFormUsesNoNewCoefficientAfterTheActualInternalYAndZBasesAreInvertedOverTheOriginalFieldDec27
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix IntermediateField
open RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
open RectangularH3.PaperPencil.V24NativeInternalFrameDec27
open scoped BigOperators Classical
noncomputable section
abbrev Forms2 (E:Type)(t m n:ℕ):=Fin 2→Matrix (Ax t n) (Ax t m) E

def actualTwoPhysicalOwnedConditions {E:Type}[Field E]{t m n:ℕ}
 (s:Fin t→E)(y:Fin t→Ax t m→E)(z:Fin t→Ax t n→E)(F:Forms2 E t m n):Prop:=
 (∀p d,actualPair (F d) (y p) (z p)=0)∧
 (∀(p:Fin t)(w:Ax t n→E),actualPair (F 0) (y p) w+s p*actualPair (F 1) (y p) w=0)∧
 (∀(p:Fin t)(w:Ax t m→E),actualPair (F 0) w (z p)+s p*actualPair (F 1) w (z p)=0)

/-- Zero-extension is used ONLY to consume the already established
injectivity of the true invertible pair of long-edge basis changes. It
does not spend a third coordinate or a three-plane dimension budget. -/
def twoOriginalSlicesWithZeroThirdForFrameInjectivity {E:Type}[Field E]{t m n:ℕ}
 (F:Forms2 E t m n):Forms E t m n:=fun d=>if h:d.val<2 then F ⟨d.val,h⟩ else 0

theorem the_actual_two_projected_physical_frame_transport_is_injective_without_any_new_frame_dec28
 {E:Type}[Field E]{t m n:ℕ}
 (Y:Matrix (Ax t m) (Ax t m) E)(Z:Matrix (Ax t n) (Ax t n) E)(hy:Y.det≠0)(hz:Z.det≠0)
 (F:Forms2 E t m n)
 (zero:∀d j i,(Z.transpose*F d*Y) j i=0):F=0 := by
 classical
 let A:=twoOriginalSlicesWithZeroThirdForFrameInjectivity F
 have Az:pullActualHeadFrame Y Z A=0:=by
   funext d i j
   change (Z.transpose*A d*Y) j i=0
   fin_cases d
   · simpa only[A,twoOriginalSlicesWithZeroThirdForFrameInjectivity,dif_pos (by decide : (0:ℕ)<2)] using zero (⟨0, by decide⟩ : Fin 2) j i
   · simpa only[A,twoOriginalSlicesWithZeroThirdForFrameInjectivity,dif_pos (by decide : (1:ℕ)<2)] using zero (⟨1, by decide⟩ : Fin 2) j i
   · simp[A,twoOriginalSlicesWithZeroThirdForFrameInjectivity]
 have aa:A=0:=by
   apply true_actual_head_frame_pullback_is_injective_without_any_form_dependent_basis Y Z hy hz
   rw[Az,map_zero]
 funext d
 have e:=congrFun aa (d.castSucc)
 simpa [A,twoOriginalSlicesWithZeroThirdForFrameInjectivity,d.isLt] using e

/-- True two-dimensional §6.129 projected pencil, on actual original
long-edge axes and with arbitrary distinct genuine slopes in its
already-paid field. The normalized same physical slices return to the
original matrix orientation; the centre ratios can be included in O.
The 2D free-cell count is exact, not the 3D form count. -/
theorem the_actual_nonzero_projected_two_head_original_physical_slices_pay_the_true_projective_owner_count_over_their_same_slope_field_dec28
 {K E:Type}[Field K][Field E][Algebra K E]{t m n B C:ℕ}
 (O:Finset E)(s:Fin t→E)(sep:Function.Injective s)
 (sm:∀p,s p∈IntermediateField.adjoin K (O:Set E))
 (y:Fin t→Ax t m→E)(z:Fin t→Ax t n→E)
 (ym:∀p i,y p i∈IntermediateField.adjoin K (O:Set E))
 (zm:∀p j,z p j∈IntermediateField.adjoin K (O:Set E))
 (hy:(actualFrame y).det≠0)(hz:(actualFrame z).det≠0)(bm:m+t=B)(cn:n+t=C)
 (F:Forms2 E t m n)(live:F≠0)(ok:actualTwoPhysicalOwnedConditions s y z F):
 ∃c:E,c≠0 ∧ ∃P:Finset E,P.card+1≤2*B*C-t*(B+C) ∧
   ∀d j i,F d j i/c∈IntermediateField.adjoin K ((O∪P:Finset E):Set E) := by
 classical
 let Y:=actualFrame y
 let Z:=actualFrame z
 let G:RectangularH3.PaperPencil.V24ProjectedTwoInternalDec28.Cells E t m n:=fun d i j=>(Z.transpose*F d*Y) j i
 have entry(d:Fin 2)(a:Ax t m)(b:Ax t n):G d a b=actualPair (F d) (Y.col a) (Z.col b):=
   actual_frame_entry_is_the_true_physical_pair_on_its_original_basis_columns Y Z (F d) a b
 have yy(p:Fin t):Y.col (.inl p)=y p:=rfl
 have zz(p:Fin t):Z.col (.inl p)=z p:=rfl
 have ownedG:RectangularH3.PaperPencil.V24ProjectedTwoInternalDec28.OwnerConditions s G:=by
   refine ⟨?_,?_,?_⟩
   · intro p d;rw[entry,yy,zz];exact ok.1 p d
   · intro p b;rw[entry,entry,yy];exact ok.2.1 p (Z.col b)
   · intro p a;rw[entry,entry,zz];exact ok.2.2 p (Y.col a)
 have alive:G≠0:=by
   intro h
   apply live
   apply the_actual_two_projected_physical_frame_transport_is_injective_without_any_new_frame_dec28 Y Z hy hz F
   intro d j i
   exact congrFun (congrFun (congrFun h d) i) j
 obtain ⟨c,nc,P,budget,paid⟩:=RectangularH3.PaperPencil.V24ProjectedTwoInternalDec28.actual_projected_two_head_nonzero_form_over_arbitrary_distinct_slopes_pays_one_true_projective_parameter_count_dec28 O s sep sm G ownedG alive bm cn
 let T0:=IntermediateField.adjoin K (O:Set E)
 let Y0:=actualFrame (fun p i=>(⟨y p i,ym p i⟩:T0))
 let Z0:=actualFrame (fun p j=>(⟨z p j,zm p j⟩:T0))
 have ey:(algebraMap T0 E).mapMatrix Y0=Y:=actual_frame_commutes_with_the_same_coefficient_map (algebraMap T0 E) _
 have ez:(algebraMap T0 E).mapMatrix Z0=Z:=actual_frame_commutes_with_the_same_coefficient_map (algebraMap T0 E) _
 have hy0:Y0.det≠0:=by intro zero;apply hy;change Y.det=0;rw[←ey,←(algebraMap T0 E).map_det,zero,map_zero]
 have hz0:Z0.det≠0:=by intro zero;apply hz;change Z.det=0;rw[←ez,←(algebraMap T0 E).map_det,zero,map_zero]
 let T:=IntermediateField.adjoin K ((O∪P:Finset E):Set E)
 have mon:T0≤T:=IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h)
 let T':IntermediateField T0 E:=IntermediateField.extendScalars mon
 refine ⟨c,nc,P,budget,?_⟩
 intro d j i
 have p:∀j i,(((algebraMap T0 E).mapMatrix Z0).transpose*F d*(algebraMap T0 E).mapMatrix Y0) j i/c∈T':=by
   intro j i
   change (((algebraMap T0 E).mapMatrix Z0).transpose*F d*(algebraMap T0 E).mapMatrix Y0) j i/c∈T
   rw[ey,ez]
   exact paid d i j
 exact reverting_both_actual_internal_basis_changes_spends_zero_extra_parameters_even_after_projective_normalization T' Z0 Y0 hz0 hy0 (F d) c p j i
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
