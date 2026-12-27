import U2TheActualFinalSharedCoefficientPencilFindsAnInjectiveGaleCorrectionOnEveryRemainingSenderDimensionWithoutAParameterCountDec26R2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RectangularH3.Gale
open Module LinearMap Submodule Set
open scoped BigOperators
noncomputable section
/-- The accepted single-parameter-pencil theorem has a normed target. Give the **coordinates** the standard norm, not an unearned norm on native quotient spaces. -/
private theorem original_pencil_on_the_actual_finite_target
 {G Z Q:Type}[AddCommGroup G][Module ℂ G][AddCommGroup Z][Module ℂ Z][FiniteDimensional ℂ Z]
 [AddCommGroup Q][Module ℂ Q][FiniteDimensional ℂ Q]
 (A:G→ₗ[ℂ](Z→ₗ[ℂ]Q))(budget:finrank ℂ Z≤finrank ℂ Q)
 (all0:∀z:Z,z≠0→∀q:Q,∃g:G,A g z=q):∃g:G,Function.Injective (A g):=by
 classical
 let e:Q≃ₗ[ℂ](Fin (finrank ℂ Q)→ℂ):=(Module.finBasis ℂ Q).equivFun
 let A':G→ₗ[ℂ](Z→ₗ[ℂ](Fin (finrank ℂ Q)→ℂ)):={
  toFun:=fun g=>e.toLinearMap.comp (A g)
  map_add':=by intro g k;ext z i;simp
  map_smul':=by intro r g;ext z i;simp }
 have wt:finrank ℂ Z≤finrank ℂ (Fin (finrank ℂ Q)→ℂ):=by simpa using budget
 obtain ⟨g,ig⟩:=u2_the_original_linear_final_shared_coefficient_system_has_one_injective_choice_if_every_nonzero_sender_tuple_surjects_and_the_original_total_slot_dimension_fits_dec26 A' wt
  (by intro z hz q;obtain ⟨g,hg⟩:=all0 z hz (e.symm q);exact ⟨g,(congrArg e hg).trans (e.apply_symm_apply q)⟩)
 refine ⟨g,fun x y xy=>ig (show e (A g x)=e (A g y) from congrArg e xy)⟩
/-- The shared coefficients vary freely only inside the genuine coefficient blocks.
The marks, sender subspaces (the actual private kernels), and the receiver quotient
spaces are fixed before giving a single coefficient table. -/
def u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27
 {V I X Y:Type} [AddCommGroup V][Module ℂ V][Fintype X][Fintype I]
 (Z:X→Submodule ℂ (I→V))(D:Y→Submodule ℂ V):
 (Y→X→I→ℂ)→ₗ[ℂ]((∀x,Z x)→ₗ[ℂ](∀h,V⧸D h)) := {
 toFun:=fun g=>{
  toFun:=fun z h=>(D h).mkQ (∑x,∑i,g h x i • (z x).val i)
  map_add':=by intro z w;funext h;simp [smul_add,Finset.sum_add_distrib];simp only [←Submodule.mkQ_apply, map_sum, map_smul]
  map_smul':=by intro c z;funext h;simp [Finset.smul_sum,smul_smul,mul_comm] }
 map_add':=by intro g k;apply LinearMap.ext;intro z;funext h;simp [add_smul,Finset.sum_add_distrib];simp only [←Submodule.mkQ_apply, map_sum, map_smul]
 map_smul':=by intro c g;apply LinearMap.ext;intro z;funext h;simp [Finset.smul_sum,smul_smul] }
/-- Full V24 6.118 native receiver/generic-sender implication.  No abstract
pointwise-surjective pencil is passed in: it is proved from literal negation of
(14) at each nonzero surviving sender, even when the surviving dimensions differ. -/
theorem u2_one_table_of_all_additional_row_coefficients_makes_the_original_gale_sum_injective_once_all_actual_nonzero_private_senders_pass_their_own_original_fourteen_at_each_receiver_dec27
 {V I X Y:Type}[AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]
 [Fintype I][Fintype X][Fintype Y](Z:X→Submodule ℂ (I→V))(D:Y→Submodule ℂ V)
 (budget:(∑x,finrank ℂ (Z x))≤∑h,finrank ℂ (V⧸D h))
 (noBad:∀x,∀z:Z x,z≠0→∀h,span ℂ (Set.range z.val)⊔D h=⊤):
 ∃g:Y→X→I→ℂ,Function.Injective (u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D g):=by
 classical
 let A:=u2_original_shared_equation_array_on_the_surviving_private_sender_kernels_dec27 Z D
 have width:finrank ℂ (∀x,Z x)≤finrank ℂ (∀h,V⧸D h):=by
  simpa only [Module.finrank_pi_fintype] using budget
 apply original_pencil_on_the_actual_finite_target A width
 intro z nz q
 obtain ⟨x,nx⟩:∃x,z x≠0:=by
  by_contra! all
  exact nz (funext all)
 have atRow(h:Y):∃k:I→ℂ,(D h).mkQ (∑i,k i • (z x).val i)=q h:=by
  obtain ⟨v,hv⟩:=(D h).mkQ_surjective (q h)
  have mem:v∈span ℂ (Set.range (z x).val)⊔D h:=by rw [noBad x (z x) nx h];exact Submodule.mem_top
  obtain ⟨w,hw,d,hd,e⟩:=Submodule.mem_sup.mp mem
  obtain ⟨g,hg⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
  use g;rw[hg,←hv,←e,map_add]
  have kill:(D h).mkQ d=0:=(Submodule.Quotient.mk_eq_zero _).mpr hd
  simp [kill]
 choose k hk using atRow
 use fun h y i=>if y=x then k h i else 0
 ext h
 change (D h).mkQ (∑y,∑i,(if y=x then k h i else 0) • (z y).val i)=q h
 have single:(∑y,∑i,(if y=x then k h i else 0) • (z y).val i)=∑i,k h i • (z x).val i:=by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ ne;simp [ne]
  · simp
 rw [single];exact hk h
end
end RectangularH3.Gale
