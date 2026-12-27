import PhysicalGaleRaw2135
import PaperGaleCompleteRows1920
import U2TheTrueSharedRowPencilOnOneBeforeMarkedOriginalRankListReturnsTheActualCompleteGaleRelationAndGridWithoutAnyIndependentFullGammaRowRankSupplierDec27EntireGroupOnceR2
import U2EverySharedCoefficientAtAllDedicatedSenderKernelsAndTheActualReceiverQuotientsIsOneCommonPencilWithNoUnprovedPointwiseSurjectivityAt661Dec27FromTheAcceptedFixedPencilR3
namespace RectangularH3.Gale
open Nodal Submodule Module LinearMap
open scoped BigOperators
noncomputable section
private theorem oneWholeCumulativeGroupOnlyForTrueRaw2135 {X I V:Type}[Fintype X][Fintype I][DecidableEq X][AddCommMonoid V]
 (f:X→I→V)(x:X):(∑ x':X,∑ i:I,if x'=x then f x' i else 0)=∑i:I,f x i:=by
 classical
 calc
  _=(∑x':X,if x'=x then ∑i:I,f x' i else 0):=by
    apply Finset.sum_congr rfl
    intro x' _
    by_cases same:x'=x <;>simp [same]
  _=_:=by simp
/-- The physical raw kernel, not merely GridSpan: only n selected
columns lie in the period, against ALL r original marked pairs. The caller
can therefore preserve the very same embedding and restricted G when moving
from the genuine original geometric solution to #133. -/
theorem u2_the_single_marked_mixed_matrix_which_pays_the_actual_shared_quotients_is_genuinely_raw_direct_on_its_distinct_selected_owners_inside_the_full_original_r_mark_list_dec27
 {a b r n h:ℕ}{X I Y J V:Type}[Fintype X][Fintype I][Fintype Y][Fintype J]
 [DecidableEq X][DecidableEq Y][AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
 (e:Fin n↪Fin r)(slots:(X×I)⊕(Y×J)≃Fin n)(rows:X⊕Y≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)
 (enc:V→ₗ[ℂ](Fin b→Fin a→ℂ))(faith:Function.Injective enc)
 (U:Fin n→Submodule ℂ V)
 (lift:∀p:Fin n,∀f:Fin b→Fin a→ℂ,Ann px py (e p) f→∃u:V,u∈U p ∧ enc u=f)
 (Z:X→Submodule ℂ (I→V))(D:Y→Submodule ℂ V)
 (privateRow:∀x,∀m:I→V,(∀i,m i∈U (slots (.inl (x,i))))→(∑i,m i)=0→m∈Z x)
 (mouth:∀(y:Y)(j:J),U (slots (.inr (y,j)))≤D y)
 (direct:∀y,∀m:J→V,(∀j,m j∈U (slots (.inr (y,j))))→(∑j,m j)=0→∀j,m j=0)
 (g:Y→X→I→ℂ)
 (inj:Function.Injective (u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D g)):
 let G:=u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27 (J:=J) g
 RawFieldDirect2135 e (fun k q=>G (rows.symm k) (slots.symm q)) px py:=by
 classical
 intro G
 let Γ:Matrix (Fin h) (Fin n) ℂ:=fun i j=>G (rows.symm i) (slots.symm j)
 intro F atAll right left rowEq
 have hF(p:Fin n):Ann px py (e p) (F p):=⟨atAll p,right p,left p⟩
 choose v mem hv using fun p=>lift p (F p) (hF p)
 have tot(k:X⊕Y):∑s:(X×I)⊕(Y×J),G k s • v (slots s)=0:=by
  apply faith
  rw [map_zero,map_sum]
  funext bb aa
  have rw0:=rowEq (rows k) bb aa
  have tr:=slots.sum_comp (fun s:Fin n=>Γ (rows k) s*F s bb aa)
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv,
    Γ,Equiv.symm_apply_apply,Pi.zero_apply] using tr.trans rw0
 have orig(x:X):(∑i:I,v (slots (.inl (x,i))))=0:=by
  simpa [G,u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27,
    Fintype.sum_sum_type,Fintype.sum_prod_type,ite_smul,oneWholeCumulativeGroupOnlyForTrueRaw2135] using tot (.inl x)
 let z:∀x,Z x:=fun x=>⟨fun i=>v (slots (.inl (x,i))), privateRow x _ (fun i=>mem _) (orig x)⟩
 have shared(y:Y):(∑x:X,∑i:I,g y x i • v (slots (.inl (x,i))))+(∑j:J,v (slots (.inr (y,j))))=0:=by
  simpa [G,u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27,
    Fintype.sum_sum_type,Fintype.sum_prod_type,ite_smul,oneWholeCumulativeGroupOnlyForTrueRaw2135] using tot (.inr y)
 have hz:(u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D g) z=0:=by
  funext y
  change (D y).mkQ (∑x:X,∑i:I,g y x i • v (slots (.inl (x,i))))=0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [eq_neg_of_add_eq_zero_left (shared y)]
  exact (D y).neg_mem ((D y).sum_mem (fun j _=>mouth y j (mem _)))
 have zero:z=0:=inj (hz.trans (map_zero _).symm)
 have first(x:X)(i:I):v (slots (.inl (x,i)))=0:=congrFun (congrArg Subtype.val (congrFun zero x)) i
 have second(y:Y)(j:J):v (slots (.inr (y,j)))=0:=by
  apply direct y (fun l=>v (slots (.inr (y,l)))) (fun l=>mem _) _ j
  simpa only [first,smul_zero,Finset.sum_const_zero,zero_add] using shared y
 intro s
 have done:v s=0:=by
  obtain ⟨p,rfl⟩:=slots.surjective s
  rcases p with ⟨x,i⟩|⟨y,j⟩
  · exact first x i
  · exact second y j
 rw [←hv,done,map_zero]
end
end RectangularH3.Gale
