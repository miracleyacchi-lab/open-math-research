import U2TheActualOriginalNoPrivateMixedGridUsesOnlyItsLiteralDirectReceiverGroupsTheTrueSenderBudgetAndEveryFourteenAtOneOriginalListOfRankManyMarksDec27ReusesExactRawArbitraryFieldNodalSpacesR2EntireGroupOnceR3
namespace RectangularH3.Gale
open Nodal LinearMap Submodule Module
open scoped BigOperators
noncomputable section
private theorem actualWholePrivateMarkedGroup6118 {X I V:Type}[Fintype X][Fintype I][DecidableEq X][AddCommMonoid V]
 (f:X→I→V)(x:X):(∑x':X,∑i:I,if x'=x then f x' i else 0)=∑i:I,f x i:=by
 classical
 calc
  _=(∑x':X,if x'=x then ∑i:I,f x' i else 0):=by
    apply Finset.sum_congr rfl
    intro x' _
    by_cases eq:x'=x <;>simp [eq]
  _=_:=by simp

/-- Actual (13) for *arbitrarily many* private rows, including separate
copies of their real owners and private coefficients, before adding the
shared rows of (14). No supplier of a reduced kernel, its dimension,
an ambient subspace representation, or the final common pencil is assumed. -/
theorem u2_the_true_original_gale_grid_is_paid_by_the_actual_private_row_quotients_and_only_the_shared_fourteens_on_their_literal_common_kernel_at_the_same_marks_dec27
 {a b c r h:ℕ}{X I Y J P:Type}[Fintype X][Fintype I][Fintype Y][Fintype J][Fintype P]
 (hd:h+c=r)(slots:(X×I)⊕(((X×P)⊕Y)×J)≃Fin r)(rows:X⊕((X×P)⊕Y)≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(w:X→P→I→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let D:((X×P)⊕Y)→Submodule ℂ V:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 let Z:X→Submodule ℂ (I→V):=fun x=>
  (Submodule.pi Set.univ (fun i=>U (slots (.inl (x,i)))) ⊓ (∑i:I,(LinearMap.proj i:(I→V)→ₗ[ℂ]V)).ker) ⊓
   ⨅p:P,(D (.inl (x,p))).comap (∑i:I,w x p i • (LinearMap.proj i:(I→V)→ₗ[ℂ]V))
 (∀y,∀m:J→V,(∀j,m j∈U (slots (.inr (y,j))))→(∑j,m j)=0→∀j,m j=0)→
 ((∑x,finrank ℂ (Z x))≤∑y:Y,finrank ℂ (V⧸D (.inr y)))→
 (∀x,∀M:Z x,M≠0→∀y:Y,span ℂ (Set.range M.val)⊔D (.inr y)=⊤)→GridSpan a b c r:=by
 classical
 intro V U D Z direct budget fourteen
 obtain ⟨g,inj⟩:=u2_one_table_of_all_additional_row_coefficients_makes_the_original_gale_sum_injective_once_all_actual_nonzero_private_senders_pass_their_own_original_fourteen_at_each_receiver_dec27 Z (fun y:Y=>D (.inr y)) budget fourteen
 let weights:((X×P)⊕Y)→X→I→ℂ:=fun y x i=>match y with
  | .inl (a,p) => if x=a then w a p i else 0
  | .inr b => g b x i
 let G:=u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27 (J:=J) weights
 let Γ:Matrix (Fin h) (Fin r) ℂ:=fun i j=>G (rows.symm i) (slots.symm j)
 apply grid_of_gale1920 hd px py Γ
 intro F hF rowEq
 have lifts (i:Fin r):∃v:V,v∈U i ∧ v.val=F i :=
   ((u2_original_nodal_ann_has_a_unique_literal_representation_in_the_actual_common_tensor_coefficient_kernel_and_exact_fixed_owner_polar_dec27 px py i (F i)).mp (hF i)).exists
 choose v mem hv using lifts
 have tot(k:X⊕((X×P)⊕Y)):∑s:(X×I)⊕(((X×P)⊕Y)×J),G k s • v (slots s)=0:=by
   apply V.subtype_injective
   rw [map_zero,map_sum]
   funext bb aa
   have r0:=rowEq (rows k) bb aa
   have tr:=slots.sum_comp (fun s:Fin r=>Γ (rows k) s*F s bb aa)
   simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Submodule.subtype_apply,hv,Γ,Equiv.symm_apply_apply,Pi.zero_apply] using tr.trans r0
 have orig(x:X):(∑i:I,v (slots (.inl (x,i))))=0:=by
   simpa [G,u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_smul,actualWholePrivateMarkedGroup6118] using tot (.inl x)
 have anyRow(y:(X×P)⊕Y):(∑x:X,∑i:I,weights y x i • v (slots (.inl (x,i)))) + (∑j:J,v (slots (.inr (y,j))))=0:=by
   simpa [G,u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_smul,actualWholePrivateMarkedGroup6118] using tot (.inr y)
 have own (y:(X×P)⊕Y):(∑j:J,v (slots (.inr (y,j))))∈D y:=
   (D y).sum_mem (fun j _=>(le_iSup (fun j:J=>U (slots (.inr (y,j)))) j) (mem _))
 have inD(y:(X×P)⊕Y):(∑x:X,∑i:I,weights y x i • v (slots (.inl (x,i))))∈D y:=by
   rw [eq_neg_of_add_eq_zero_left (anyRow y)]; exact (D y).neg_mem (own y)
 have designated(x:X)(p:P):(∑i:I,w x p i • v (slots (.inl (x,i))))∈D (.inl (x,p)):=by
   simpa only [weights,ite_smul,zero_smul,actualWholePrivateMarkedGroup6118] using inD (.inl (x,p))
 let z:∀x,Z x:=fun x=>⟨fun i=>v (slots (.inl (x,i))),⟨
   ⟨Submodule.mem_pi.mpr (fun i _=>mem _), LinearMap.mem_ker.mpr (by
     simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using orig x)⟩,
   (Submodule.mem_iInf _).mpr (fun p=>by
     change (∑i:I,w x p i • (LinearMap.proj i:(I→V)→ₗ[ℂ]V)) (fun i=>v (slots (.inl (x,i)))) ∈ D (.inl (x,p))
     simpa only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply] using designated x p)⟩⟩
 have hz:(u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z (fun y:Y=>D (.inr y)) g) z=0:=by
   funext y
   change (D (.inr y)).mkQ (∑x:X,∑i:I,g y x i • v (slots (.inl (x,i))))=0
   exact (Submodule.Quotient.mk_eq_zero _).mpr (inD (.inr y))
 have clear:z=0:=inj (hz.trans (map_zero _).symm)
 have first(x:X)(i:I):v (slots (.inl (x,i)))=0:=congrFun (congrArg Subtype.val (congrFun clear x)) i
 have second(y:(X×P)⊕Y)(j:J):v (slots (.inr (y,j)))=0:=by
   apply direct y (fun k=>v (slots (.inr (y,k)))) (fun k=>mem _) _ j
   simpa only [first,smul_zero,Finset.sum_const_zero,zero_add] using anyRow y
 intro t
 have dead:v t=0:=by
   obtain ⟨p,rfl⟩:=slots.surjective t
   rcases p with ⟨x,i⟩|⟨y,j⟩
   · exact first x i
   · exact second y j
 exact (hv t).symm.trans (congrArg Subtype.val dead)
end
end RectangularH3.Gale
