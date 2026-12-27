import U2TheActualSharedMixedSenderCoefficientArrayHasOnePrefixSupportedInjectiveChoiceAcrossAllTrueReceiverRowsWithoutAssumingSurjectivityOntoForbiddenQuotientsDec27
import U2TheTrueChronologicalOrderOfAllPrivateAndSharedRowsAtAnyUnroundedSenderDensityPaysEveryPrefixAndBuildsTheOriginalFloorSupportedBaseAndExtraCoefficientTableAtEveryPositivePrivateCountDec27
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace RectangularH3.Gale
open LinearMap Submodule Module
open scoped BigOperators
noncomputable section
/-- The x genuine post-private spaces need not coincide; their original
receiver quotients need not coincide either. Choose coordinates only after
fixing the real marks and all dedicated rows; the actual final output
remains coefficients on the genuine owner components, zero outside the
permitted original row prefix. Only the allowed instances of (14) are used. -/
theorem u2_the_genuine_post_private_sender_tuples_are_jointly_detected_at_one_single_original_ferrers_coefficient_table_from_only_their_true_prefix_fourteens_and_critical_unrounded_budget_dec27
 {V I:Type}[AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V][Fintype I]
 {x y p t s:ℕ}(xp:0<x)(fit:x*t≤y*s)
 (Z:Fin x→Submodule ℂ (I→V))(D:Fin y→Submodule ℂ V)
 (dz:∀i,finrank ℂ (Z i)=t)(dd:∀j,finrank ℂ (V⧸D j)=s):
 let prefix:=fun i:Fin x=>((i.val+1)*y+(x-1))/x
 (∀i (j:Fin y),j.val<prefix i→∀v:Z i,v≠0→span ℂ (Set.range v.val)⊔D j=⊤) →
 ∃g:Fin x→Fin y→I→ℂ,(∀i j,prefix i≤j.val→g i j=0) ∧
   ∀z:(∀i,Z i),(∀j,(∑i,∑a:I,g i j a • (z i).val a)∈D j)→∀i,z i=0:=by
 classical
 intro prefix fourteens
 let L(i:Fin x):Z i≃ₗ[ℂ](Fin t→ℂ):=(Module.finBasisOfFinrankEq ℂ (Z i) (dz i)).equivFun
 let R(j:Fin y):(V⧸D j)≃ₗ[ℂ](Fin s→ℂ):=(Module.finBasisOfFinrankEq ℂ (V⧸D j) (dd j)).equivFun
 let U(i:Fin x)(j:Fin y):(I→ℂ)→ₗ[ℂ](Z i→ₗ[ℂ](V⧸D j)) := {
  toFun:=fun g=>{toFun:=fun v=>(D j).mkQ (∑a:I,g a • v.val a)
                  map_add':=by intro f h;simp [smul_add,Finset.sum_add_distrib]
                  map_smul':=by intro c f;simp [Finset.smul_sum,smul_smul,mul_comm] }
  map_add':=by intro g k;ext v;simp [add_smul,Finset.sum_add_distrib]
  map_smul':=by intro c g;ext v;simp [Finset.smul_sum,smul_smul] }
 let A(i:Fin x)(j:Fin y):(I→ℂ)→ₗ[ℂ]((Fin t→ℂ)→ₗ[ℂ](Fin s→ℂ)) := {
   toFun:=fun g=>(R j).toLinearMap.comp ((U i j g).comp (L i).symm.toLinearMap)
   map_add':=by intro a b;ext z l;simp
   map_smul':=by intro c a;ext z l;simp }
 obtain ⟨sched,_⟩:=u2_the_actual_row_of_each_true_sender_keeps_its_own_extra_column_and_enough_shared_room_after_all_its_preceding_dedicated_receivers_dec27 (p:=p) xp fit
 have mono:Monotone prefix:=by
   intro i j le;apply Nat.div_le_div_right
   exact Nat.add_le_add_right (Nat.mul_le_mul_right y (Nat.succ_le_succ le)) _
 have points(i:Fin x)(j:Fin y)(allow:j.val<prefix i)(v:Fin t→ℂ)(vn:v≠0):
     Function.Surjective (fun g:I→ℂ=>A i j g v):=by
   intro q
   let u:Z i:=(L i).symm v
   have nz:u≠0:=fun eq=>vn (by simpa [u] using congrArg (L i) eq)
   obtain ⟨b,hb⟩:=(D j).mkQ_surjective ((R j).symm q)
   have inside:b∈span ℂ (Set.range u.val)⊔D j:=by rw[fourteens i j allow u nz];exact mem_top
   obtain ⟨w,hw,d,hd,sum⟩:=Submodule.mem_sup.mp inside
   obtain ⟨g,hg⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp hw
   have zero:(D j).mkQ d=0:=(Submodule.Quotient.mk_eq_zero _).mpr hd
   refine ⟨g,?_⟩
   change (R j) ((D j).mkQ (∑a:I,g a • u.val a))=q
   rw[hg,←(R j).apply_symm_apply q,←hb,←sum,map_add,zero,add_zero]
 obtain ⟨g,out,detect⟩:=u2_every_one_of_the_actual_original_allowed_receiver_rows_supplies_its_own_true_fourteen_then_the_single_combined_triangular_sender_array_has_full_column_rank_without_using_any_forbidden_coefficient_dec27 y x A prefix
   (fun i=>(sched i).2.2.2) mono points (fun i=>by simpa only [Module.finrank_pi,Fintype.card_fin] using (sched i).2.2.1)
 refine ⟨g,out,?_⟩
 intro z rows
 let u:Fin x→(Fin t→ℂ):=fun i=>L i (z i)
 have kill:(fun j:Fin y=>∑i:Fin x,(A i j (g i j)) (u i))=0:=by
   funext j
   have van:(D j).mkQ (∑i,∑a:I,g i j a • (z i).val a)=0:=(Submodule.Quotient.mk_eq_zero _).mpr (rows j)
   have eq:=congrArg (R j) van
   simpa only [A,U,u,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,map_sum,map_zero,Pi.zero_apply] using eq
 have same:u=0:=detect (by simpa only [map_zero,Finset.sum_const_zero,Pi.zero_apply] using kill)
 intro i
 exact (L i).injective (by simpa only [map_zero,Pi.zero_apply,u] using congrFun same i)
end
end RectangularH3.Gale
