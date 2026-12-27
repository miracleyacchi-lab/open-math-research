import PaperGaleCompleteRows1920
import U2EverySharedCoefficientAtAllDedicatedSenderKernelsAndTheActualReceiverQuotientsIsOneCommonPencilWithNoUnprovedPointwiseSurjectivityAt661Dec27FromTheAcceptedFixedPencilR3
namespace RectangularH3.Gale
open Nodal Submodule Module LinearMap
open scoped BigOperators
noncomputable section
/-- Original p=0 rows. Initial sender row reads only its own (m+1)
slots. Each additional row uses its own m receiver slots and the
entries of ONE common coefficient table, with no independent rows
created for each sender. -/
def u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27
 {X I Y J:Type}[DecidableEq X][DecidableEq Y](g:Y→X→I→ℂ):
 X⊕Y→(X×I)⊕(Y×J)→ℂ
 | .inl x,.inl (x',_) => if x'=x then 1 else 0
 | .inl _,.inr _ => 0
 | .inr y,.inl (x,i) => g y x i
 | .inr y,.inr (y',_) => if y'=y then 1 else 0

private theorem singleWholeMarkedGroupContribution {X I V:Type}[Fintype X][Fintype I][DecidableEq X][AddCommMonoid V]
 (f:X→I→V)(x:X):(∑ x':X,∑ i:I,if x'=x then f x' i else 0)=∑i:I,f x i:=by
 classical
 calc
  _=(∑x':X,if x'=x then ∑i:I,f x' i else 0):=by
    apply Finset.sum_congr rfl
    intro x' _
    by_cases same:x'=x <;>simp [same]
  _=_:=by simp
/-- Pure final consumer of (13)/(14). V is the *true* common E-dimensional
space, not all ab coefficient forms. enc embeds it into actual complex
coefficient forms on the original a,b axes, so no false full-span condition
in ab dimensions is made. A single common set of r genuine pairs comes
before all annihilators and all row coefficients.
No already-unconditional input or full-rank Gale hypothesis is assumed. -/
theorem u2_shared_coefficients_on_one_true_beforemarked_native_rank_list_really_build_the_original_complete_grid_from_the_literal_postmark_fourteen_and_dimension_budget_dec27
 {a b c r h:ℕ}{X I Y J V:Type}[Fintype X][Fintype I][Fintype Y][Fintype J]
 [AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
 (hd:h+c=r)(slots:(X×I)⊕(Y×J)≃Fin r)(rows:X⊕Y≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)
 (enc:V→ₗ[ℂ](Fin b→Fin a→ℂ))(faith:Function.Injective enc)
 (U:Fin r→Submodule ℂ V)
 (lift:∀p:Fin r,∀f:Fin b→Fin a→ℂ,Ann px py p f→∃u:V,u∈U p ∧ enc u=f)
 (Z:X→Submodule ℂ (I→V))(D:Y→Submodule ℂ V)
 (privateRow:∀x,∀m:I→V,(∀i,m i∈U (slots (.inl (x,i))))→(∑i,m i)=0→m∈Z x)
 (mouth:∀(y:Y)(j:J),U (slots (.inr (y,j)))≤D y)
 (direct:∀y,∀m:J→V,(∀j,m j∈U (slots (.inr (y,j))))→(∑j,m j)=0→∀j,m j=0)
 (budget:(∑x,finrank ℂ (Z x))≤∑y,finrank ℂ (V⧸D y))
 (fourteen:∀x,∀z:Z x,z≠0→∀y,span ℂ (Set.range z.val)⊔D y=⊤):
 GridSpan a b c r:=by
 classical
 obtain ⟨g,inj⟩:=u2_one_table_of_all_additional_row_coefficients_makes_the_original_gale_sum_injective_once_all_actual_nonzero_private_senders_pass_their_own_original_fourteen_at_each_receiver_dec27 Z D budget fourteen
 let G:=u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27 (J:=J) g
 let Γ:Matrix (Fin h) (Fin r) ℂ:=fun i j=>G (rows.symm i) (slots.symm j)
 apply grid_of_gale1920 hd px py Γ
 intro F hF rowEq
 choose v mem hv using fun p=>lift p (F p) (hF p)
 have tot(k:X⊕Y):∑s:(X×I)⊕(Y×J),G k s • v (slots s)=0:=by
  apply faith
  rw [map_zero,map_sum]
  funext bb aa
  have rw0:=rowEq (rows k) bb aa
  have tr:=slots.sum_comp (fun s:Fin r=>Γ (rows k) s*F s bb aa)
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hv,
    Γ,Equiv.symm_apply_apply,Pi.zero_apply] using tr.trans rw0
 have orig(x:X):(∑i:I,v (slots (.inl (x,i))))=0:=by
  simpa [G,u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27,
    Fintype.sum_sum_type,Fintype.sum_prod_type,ite_smul,singleWholeMarkedGroupContribution] using tot (.inl x)
 let z:∀x,Z x:=fun x=>⟨fun i=>v (slots (.inl (x,i))), privateRow x _ (fun i=>mem _) (orig x)⟩
 have shared(y:Y):(∑x:X,∑i:I,g y x i • v (slots (.inl (x,i))))+(∑j:J,v (slots (.inr (y,j))))=0:=by
  simpa [G,u2_same_gale_matrix_of_real_initial_and_all_shared_additional_pzero_rows_dec27,
    Fintype.sum_sum_type,Fintype.sum_prod_type,ite_smul,singleWholeMarkedGroupContribution] using tot (.inr y)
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
