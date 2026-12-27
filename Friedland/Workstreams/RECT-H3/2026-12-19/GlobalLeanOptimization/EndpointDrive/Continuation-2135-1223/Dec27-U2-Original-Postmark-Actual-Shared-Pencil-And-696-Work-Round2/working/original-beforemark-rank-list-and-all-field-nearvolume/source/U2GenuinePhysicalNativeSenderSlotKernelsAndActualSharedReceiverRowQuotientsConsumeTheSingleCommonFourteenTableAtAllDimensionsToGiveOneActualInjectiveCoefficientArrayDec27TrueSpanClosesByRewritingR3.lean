import U2EverySharedCoefficientAtAllDedicatedSenderKernelsAndTheActualReceiverQuotientsIsOneCommonPencilWithNoUnprovedPointwiseSurjectivityAt661Dec27FromTheAcceptedFixedPencilR3
import U2OneGenuineSenderKernelChartAndOriginalIndependentReceiverCutTableWithItsFullSeparatePrivateRanksDec27R2
namespace RectangularH3.Gale
open Module LinearMap Matrix Submodule Set
open scoped BigOperators
noncomputable section
/-- Use the *same actual* native vector of each fine slot for both the
sender row equation and the later shared coefficients. -/
def u2_real_preselected_sender_component_dec27 {I T V:Type}[Fintype T][AddCommGroup V][Module ℂ V]
 (w:I→T→V):(I×T→ℂ)→ₗ[ℂ](I→V):={
 toFun:=fun f i=>∑t:T,f (i,t) • w i t
 map_add':=by intro f g;funext i;simp [add_smul,Finset.sum_add_distrib]
 map_smul':=by intro a f;funext i;simp [smul_smul,Finset.smul_sum]}
def u2_actual_sender_space_after_the_initial_uncorrected_row_equation_dec27 {E:ℕ}{I T:Type}[Fintype I][Fintype T]
 (w:I→T→Fin E→ℂ):Submodule ℂ (I→Fin E→ℂ):=
 let A:Matrix (Fin E) (I×T) ℂ:=fun e q=>w q.1 q.2 e
 A.mulVecLin.ker.map (u2_real_preselected_sender_component_dec27 w)
/-- The sender submodule in the final coefficient pencil has no external
dimension or semantic supplier.  It is a linear image of the exact slot
kernel; its vectors and sums are precisely components on the original rows. -/
theorem u2_the_actual_native_sender_component_space_really_satisfies_the_finrank_and_derived_original_row_semantics_dec27
 {E:ℕ}{I T:Type}[Fintype I][Fintype T](w:I→T→Fin E→ℂ) :
 let A:Matrix (Fin E) (I×T) ℂ:=fun e q=>w q.1 q.2 e
 let V:=u2_actual_sender_space_after_the_initial_uncorrected_row_equation_dec27 w
 finrank ℂ V≤finrank ℂ A.mulVecLin.ker ∧
 (∀M:I→Fin E→ℂ,M∈V ↔ (∀i,M i∈span ℂ (range (w i))) ∧ (∑i,M i)=0):=by
 classical
 intro A V
 let comp:=u2_real_preselected_sender_component_dec27 w
 change finrank ℂ (A.mulVecLin.ker.map comp)≤_ ∧ _
 refine ⟨Submodule.finrank_map_le comp _,?_⟩
 have eqAt (u:I×T→ℂ)(e:Fin E):(∑i:I,comp u i) e=A.mulVecLin u e:=by
  change (∑i:I,∑t:T,u (i,t) • w i t) e=∑q:I×T,_*_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_prod_type,A,mul_comm]
 intro M
 constructor
 · rintro ⟨u,ku,rfl⟩
   refine ⟨?_,?_⟩
   · intro i
     exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun t=>u (i,t),rfl⟩
   · funext e
     rw[eqAt]
     exact congrFun (LinearMap.mem_ker.mp ku) e
 · rintro ⟨bel,sum0⟩
   choose coef h using fun i=>(Submodule.mem_span_range_iff_exists_fun ℂ).mp (bel i)
   let u:I×T→ℂ:=fun q=>coef q.1 q.2
   have hit:comp u=M:=funext h
   refine ⟨u,LinearMap.mem_ker.mpr ?_,hit⟩
   funext e
   rw[←eqAt,hit,sum0]
/-- Original postmark correction, including finite counts of shared receiver
rows and true sender kernels. Only ordinary sender sum-zero tuples and the
actual complex (14) in one common configuration occur in the premises.
There is no separate codimension of a postulated surviving coefficient map. -/
theorem u2_the_paper_final_gale_coefficient_array_is_really_injective_on_exactly_all_its_actual_original_slot_kernel_components_of_one_unrounded_p_zero_configuration_dec27
 {E t s:ℕ}{I T X Y:Type}[Fintype I][Fintype T][Fintype X][Fintype Y]
 (w:X→I→T→Fin E→ℂ)(D:Y→Submodule ℂ (Fin E→ℂ))
 (dim:∀x,let A:Matrix (Fin E) (I×T) ℂ:=fun e q=>w x q.1 q.2 e;
          finrank ℂ A.mulVecLin.ker=t)
 (q:∀y,finrank ℂ ((Fin E→ℂ)⧸D y)=s)
 (fit:Fintype.card X*t≤Fintype.card Y*s)
 (noBad:∀x,∀M:I→Fin E→ℂ,(∀i,M i∈span ℂ (range (w x i)))→(∑i,M i)=0→M≠0→∀y,
      span ℂ (range M)⊔D y=⊤):
 let Z:=fun x=>u2_actual_sender_space_after_the_initial_uncorrected_row_equation_dec27 (w x)
 ∃g:Y→X→I→ℂ,Function.Injective (u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D g):=by
 classical
 intro Z
 have desc:=fun x=>u2_the_actual_native_sender_component_space_really_satisfies_the_finrank_and_derived_original_row_semantics_dec27 (w x)
 apply u2_one_table_of_all_additional_row_coefficients_makes_the_original_gale_sum_injective_once_all_actual_nonzero_private_senders_pass_their_own_original_fourteen_at_each_receiver_dec27 Z D
 · have lim:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>(desc x).1.trans (dim x).le)
   calc
    (∑x,finrank ℂ (Z x))≤∑_:X,t:=lim
    _=Fintype.card X*t:=by simp
    _≤Fintype.card Y*s:=fit
    _=∑y,finrank ℂ ((Fin E→ℂ)⧸D y):=by simp [q]
 · intro x M ne y
   obtain ⟨allowed,sum0⟩:=((desc x).2 _).mp M.property
   exact noBad x M.val allowed sum0 (fun h=>ne (Subtype.ext h)) y
end
end RectangularH3.Gale
