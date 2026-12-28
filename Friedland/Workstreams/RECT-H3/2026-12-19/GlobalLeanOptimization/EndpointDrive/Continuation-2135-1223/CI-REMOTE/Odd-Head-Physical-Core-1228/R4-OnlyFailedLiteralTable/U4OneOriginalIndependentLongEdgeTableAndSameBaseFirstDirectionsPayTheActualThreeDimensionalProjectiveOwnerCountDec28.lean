import U4OriginalThreeHeadSameProjectiveFreeParameterFieldReturnsToAllOriginalPhysicalCoefficientsDec28
import U4SameAlgebraicallyIndependentActualLongEdgeMarksHaveBothFramesOverTheirExactInternalFieldDec28
import U4OriginalOneCommonIndependentMarkTableCannotPayTheActualProjectiveOwnerAndAllGenuineGroupSurplusCountsDec27
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix IntermediateField
open RectangularH3.PaperPencil.V24ActualPlaneMarkOpenDec27
open RectangularH3.PaperPencil.V24ActualLongEdgeBasisDec28
open scoped BigOperators Classical
noncomputable section

/-- Merely relabeling the original long physical axes preserves the
very same bilinear pairing. In particular, no differently chosen or
additional marked point is involved in the owned-coordinate proof. -/
theorem actual_pair_reindex_two_finite_axes_preserves_the_same_original_bilinear_value_dec28
 {E B C B' C':Type}[Field E][Fintype B][Fintype C][Fintype B'][Fintype C']
 (eb:B'≃B)(ec:C'≃C)(F:Matrix C B E)(y:B'→E)(z:C'→E):
 actualPair (fun j i=>F (ec j) (eb i)) y z=actualPair F (y∘eb.symm) (z∘ec.symm) := by
 classical
 unfold actualPair
 refine Fintype.sum_equiv eb _ _ ?_
 intro i
 refine Fintype.sum_equiv ec _ _ ?_
 intro j
 simp only[Function.comp_apply,Equiv.symm_apply_apply]

/-- Exact original V24 literal mark table. First directions are actual
base-field marks fixed before this independent extension table, while
all internal marked Y/Z coordinates are the literal left labels. The
same physical nonzero form pays its true projective owner count on the
unaltered C×B slices; the original outside-group consumer can use this
P and F/c immediately. No premised finrank or field-membership supply. -/
theorem one_original_independent_table_and_base_first_marks_supply_the_exact_original_owned_projective_parameter_field_for_three_head_dec28
 {K E:Type}[Field K][Field E][Algebra K E]{t B C groups:ℕ}(size:Fin groups→ℕ)
 (table:V24LocalActualMarkLabelsDec27 B C t groups size→E)(ind:AlgebraicIndependent K table)
 (x:Fin t→P3 K)(nz:∀p,x p 0≠0)(sep:Function.Injective (fun p=>x p 1/x p 0))
 (bt:t≤B)(ct:t≤C)
 (F:Fin 3→Matrix (Fin C) (Fin B) E)(live:F≠0)
 (owned:(∀p d,actualPair (F d) (fun i=>table (.inl (p,.inl i))) (fun j=>table (.inl (p,.inr j)))=0) ∧
    (∀(p:Fin t)(w:Fin C→E),dot3 (fun d=>algebraMap K E (x p d))
      (fun d=>actualPair (F d) (fun i=>table (.inl (p,.inl i))) w)=0) ∧
    (∀(p:Fin t)(w:Fin B→E),dot3 (fun d=>algebraMap K E (x p d))
      (fun d=>actualPair (F d) w (fun j=>table (.inl (p,.inr j))))=0)):
 ∃c:E,c≠0 ∧ ∃P:Finset E,P.card+1≤3*B*C-t*(B+C+1) ∧
  ∀d j i,F d j i/c∈IntermediateField.adjoin K
   (((Finset.univ.image (fun p:Fin t×(Fin B⊕Fin C)=>table (.inl p)))∪P:Finset E):Set E) := by
 classical
 let m:=B-t
 let n:=C-t
 have bm:m+t=B:=by dsimp[m];omega
 have cn:n+t=C:=by dsimp[n];omega
 let eb:Ax t m≃Fin B:=finSumFinEquiv.trans (finCongr (show t+m=B by omega))
 let ec:Ax t n≃Fin C:=finSumFinEquiv.trans (finCongr (show t+n=C by omega))
 let sy:(Fin t×Ax t m)↪V24LocalActualMarkLabelsDec27 B C t groups size:={
   toFun:=fun p=>.inl (p.1,.inl (eb p.2))
   inj':=by
     intro a b h
     have e:=Sum.inl.inj h
     have erow : a.1 = b.1 := congrArg (fun q : Fin t × (Fin B ⊕ Fin C) => q.1) e
     have ecol : (Sum.inl (eb a.2) : Fin B ⊕ Fin C) = Sum.inl (eb b.2) :=
       congrArg (fun q : Fin t × (Fin B ⊕ Fin C) => q.2) e
     exact Prod.ext erow (eb.injective (Sum.inl.inj ecol))}
 let sz:(Fin t×Ax t n)↪V24LocalActualMarkLabelsDec27 B C t groups size:={
   toFun:=fun p=>.inl (p.1,.inr (ec p.2))
   inj':=by
     intro a b h
     have e:=Sum.inl.inj h
     have erow : a.1 = b.1 := congrArg (fun q : Fin t × (Fin B ⊕ Fin C) => q.1) e
     have ecol : (Sum.inr (ec a.2) : Fin B ⊕ Fin C) = Sum.inr (ec b.2) :=
       congrArg (fun q : Fin t × (Fin B ⊕ Fin C) => q.2) e
     exact Prod.ext erow (ec.injective (Sum.inr.inj ecol))}
 let y:Fin t→Ax t m→E:=fun p i=>table (sy (p,i))
 let z:Fin t→Ax t n→E:=fun p j=>table (sz (p,j))
 let x':Fin t→P3 E:=fun p d=>algebraMap K E (x p d)
 let G:Forms E t m n:=fun d j i=>F d (ec j) (eb i)
 let O:Finset E:=Finset.univ.image (fun p:Fin t×(Fin B⊕Fin C)=>table (.inl p))
 let T:=IntermediateField.adjoin K (O:Set E)
 have xm (p:Fin t)(d:Fin 3):x' p d∈T:=T.algebraMap_mem _
 have ym (p:Fin t)(i:Ax t m):y p i∈T:=
   IntermediateField.subset_adjoin K _ (Finset.mem_image.mpr ⟨(p,.inl (eb i)),Finset.mem_univ _,rfl⟩)
 have zm (p:Fin t)(j:Ax t n):z p j∈T:=
   IntermediateField.subset_adjoin K _ (Finset.mem_image.mpr ⟨(p,.inr (ec j)),Finset.mem_univ _,rfl⟩)
 have hy:(actualFrame y).det≠0:=actual_independent_original_long_edge_coordinates_have_the_true_nonzero_frame_determinant table ind sy
 have hz:(actualFrame z).det≠0:=actual_independent_original_long_edge_coordinates_have_the_true_nonzero_frame_determinant table ind sz
 have nz' (p:Fin t):x' p 0≠0:=(map_ne_zero (algebraMap K E)).mpr (nz p)
 have sep':Function.Injective (fun p=>x' p 1/x' p 0):=by
   intro p q e
   apply sep
   apply (algebraMap K E).injective
   simpa only[x',map_div₀] using e
 have Glive:G≠0:=by
   intro h
   apply live
   funext d j i
   change F d j i = 0
   have e : G d (ec.symm j) (eb.symm i) = 0 := by
     rw [h] <;> rfl
   change F d (ec (ec.symm j)) (eb (eb.symm i)) = 0 at e
   simpa only [Equiv.apply_symm_apply] using e
 have yo(p:Fin t):y p∘eb.symm=(fun i=>table (.inl (p,.inl i))):=by
   funext i
   change table (.inl (p,.inl (eb (eb.symm i))))=_
   rw[Equiv.apply_symm_apply]
 have zo(p:Fin t):z p∘ec.symm=(fun j=>table (.inl (p,.inr j))):=by
   funext j
   change table (.inl (p,.inr (ec (ec.symm j))))=_
   rw[Equiv.apply_symm_apply]
 have pair(d:Fin 3)(u:Ax t m→E)(v:Ax t n→E):
    actualPair (G d) u v=actualPair (F d) (u∘eb.symm) (v∘ec.symm):=
   actual_pair_reindex_two_finite_axes_preserves_the_same_original_bilinear_value_dec28 eb ec (F d) u v
 have ok:physicalHeadConditions x' y z G:=by
   refine ⟨?_,?_,?_⟩
   · intro p d
     rw[pair,yo,zo];exact owned.1 p d
   · intro p w
     have e:(fun d=>actualPair (G d) (y p) w)=(fun d=>actualPair (F d) (fun i=>table (.inl (p,.inl i))) (w∘ec.symm)):=by
       funext d;rw[pair,yo]
     rw[e];exact owned.2.1 p (w∘ec.symm)
   · intro p w
     have e:(fun d=>actualPair (G d) w (z p))=(fun d=>actualPair (F d) (w∘eb.symm) (fun j=>table (.inl (p,.inr j)))):=by
       funext d;rw[pair,zo]
     rw[e];exact owned.2.2 p (w∘eb.symm)
 obtain ⟨c,cnz,P,budget,pay⟩:=actual_three_head_nonzero_physical_annihilator_has_all_original_coefficients_in_the_one_true_projective_parameter_field_dec28 O x' y z xm ym zm nz' sep' hy hz bm cn G Glive ok
 refine ⟨c,cnz,P,budget,?_⟩
 intro d j i
 have e:=pay d (ec.symm j) (eb.symm i)
 simpa only[G,Equiv.apply_symm_apply] using e
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
