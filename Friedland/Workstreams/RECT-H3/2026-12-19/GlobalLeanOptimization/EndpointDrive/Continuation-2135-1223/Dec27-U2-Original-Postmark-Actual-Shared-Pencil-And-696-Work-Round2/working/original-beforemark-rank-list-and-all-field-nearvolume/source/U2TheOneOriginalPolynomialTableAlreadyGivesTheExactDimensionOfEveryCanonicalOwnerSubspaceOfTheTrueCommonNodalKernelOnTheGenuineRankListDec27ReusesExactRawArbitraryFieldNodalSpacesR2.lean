import U2OneOriginalListOfTheRankManyPairsDefinesItsTrueCommonNodalKernelAndEachExactPolarBeforeSenderLabellingWithoutAnyLinearPresentationSupplierDec27ReusesExactRawArbitraryFieldNodalSpacesR2
import U2EveryNativePolarAtOneActualOriginalPointHasTheSameTrueDimensionAndIsExactlyTheColumnSpaceOfItsFixedGlobalPolynomialMatrixDec25
namespace RectangularH3.Gale
open Nodal Matrix MvPolynomial LinearMap Module Submodule
open scoped BigOperators
noncomputable section
/-- The accepted global polar parameterization already supplies the
dimensions needed in the exact downstream original p=0 receiver and
sender budget. Its columns are the genuine ann forms inside the same
beforemarked common kernel; it is not a different ambient vector space. -/
theorem u2_the_original_irredundant_global_polar_column_table_has_exactly_its_d_dimensions_inside_each_true_owner_of_the_same_canonical_beforemarked_nodal_kernel_dec27
 (a b r d:ℕ)(ap:0<a)(bp:0<b)(room:r-1≤(a-1)*(b-1))(excess:a*b-(r+a+b-2)=d):
 Contact.Generic (fun z:Vars (Fin a) (Fin b) (Fin r)→ℂ=>∀p:Fin r,
 finrank ℂ (u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27
   (fun q i=>z (q,.inl i)) (fun q j=>z (q,.inr j)) p)=d):=by
 classical
 obtain ⟨W,good⟩:=u2_one_true_original_generic_mark_list_has_fixed_polynomial_d_column_tables_for_every_native_polar_with_its_exact_image_and_no_kernel a b r d ap bp room excess
 apply good.mono
 intro z all p
 let px(q:Fin r)(i:Fin a):=z (q,.inl i)
 let py(q:Fin r)(j:Fin b):=z (q,.inr j)
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let H:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py p
 let e:H→ₗ[ℂ](Fin b→Fin a→ℂ):=V.subtype.comp H.subtype
 let M:=(W p).map (eval z)
 let l:(Fin d→ℂ)→ₗ[ℂ](Fin b→Fin a→ℂ):=LinearMap.pi fun j=>LinearMap.pi fun i=>(LinearMap.proj (j,i)).comp M.mulVecLin
 have leq(w:Fin d→ℂ)(j:Fin b)(i:Fin a):l w j i=(M*ᵥw) (j,i):=rfl
 have linj:Function.Injective l:=by
  intro w v hv;apply (all p).1;funext q
  exact congrFun (congrFun hv q.1) q.2
 have einj:Function.Injective e:=by
  intro i j u;exact Subtype.ext (Subtype.ext u)
 have er:LinearMap.range e=LinearMap.range l:=by
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    have ann:Ann px py p (e u):=by
     apply (u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27 px py p (e u)).mpr
     exact ⟨u.val,⟨u.property,rfl⟩,fun v same=>Subtype.ext same.2⟩
    obtain ⟨t,ht⟩:=((all p).2 _).mp ann
    exact ⟨t,funext (fun j=>funext (ht j))⟩
  · rintro ⟨t,rfl⟩
    have ann:Ann px py p (l t):=((all p).2 _).mpr ⟨t,fun j i=>(leq t j i).symm⟩
    obtain ⟨v,inV,_⟩:=(u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27 px py p (l t)).mp ann
    exact ⟨⟨v,inV.1⟩,inV.2⟩
 change finrank ℂ H=d
 calc
  _=finrank ℂ (LinearMap.range e):=(LinearMap.finrank_range_of_inj einj).symm
  _=finrank ℂ (LinearMap.range l):=congrArg (fun S:Submodule ℂ (Fin b→Fin a→ℂ)=>finrank ℂ S) er
  _=d:=by rw [LinearMap.finrank_range_of_inj linj,Module.finrank_pi,Fintype.card_fin]
end
end RectangularH3.Gale
