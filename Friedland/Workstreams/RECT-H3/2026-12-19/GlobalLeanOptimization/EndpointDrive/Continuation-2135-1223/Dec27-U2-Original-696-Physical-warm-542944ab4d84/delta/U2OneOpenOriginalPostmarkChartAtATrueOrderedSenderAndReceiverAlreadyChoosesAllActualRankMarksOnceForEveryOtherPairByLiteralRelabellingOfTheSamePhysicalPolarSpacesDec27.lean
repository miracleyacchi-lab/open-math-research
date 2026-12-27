import U2AnyActualUnrestrictedRawFieldPeriodConstrainsTheSumOfTheTrueMarkedNativePolarDimensionsWithNoGenericityAssumptionDec26R4
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set
namespace RectangularH3.Gale.GenuineOneChartOnAllFixedLabelsDec27
open LinearMap Submodule MvPolynomial
open scoped BigOperators
noncomputable section
theorem one_permutation_of_all_original_marks_carries_any_ordered_distinct_local_selection_to_any_other
 {I R:Type}[Fintype I][Fintype R](e t:I↪R):∃g:Equiv.Perm R,∀i,g (e i)=t i:=by
 classical
 let S:=Set.range e
 let T:=Set.range t
 let U:I≃S:=Equiv.ofInjective e e.injective
 let V:I≃T:=Equiv.ofInjective t t.injective
 let z:S≃T:=U.symm.trans V
 have same:Fintype.card S=Fintype.card T:=Fintype.card_congr z
 have rest:Fintype.card (Sᶜ:Set R)=Fintype.card (Tᶜ:Set R):=by rw [Fintype.card_compl_set,Fintype.card_compl_set,same]
 let tail:=Fintype.equivOfCardEq rest
 let g:Equiv.Perm R:=(Equiv.Set.sumCompl S).symm.trans ((Equiv.sumCongr z tail).trans (Equiv.Set.sumCompl T))
 refine ⟨g,?_⟩
 intro i
 change (Equiv.Set.sumCompl T) ((Equiv.sumCongr z tail) ((Equiv.Set.sumCompl S).symm (e i)))=t i
 have use:(Equiv.Set.sumCompl S).symm (e i)=Sum.inl (U i):=Equiv.Set.sumCompl_symm_apply (U i)
 rw [use]
 change (V (U.symm (U i))).val=t i
 rw [U.symm_apply_apply];rfl

/-- Arbitrary common polynomial chart may depend on all the unselected
marks as well. We permute that entire original roster, never just the
local slots leaving the other global nodal equations behind. -/
theorem all_relabelled_copies_of_one_nonzero_physical_polynomial_have_a_single_common_marking
 {K Ω J:Type}[Field K][Infinite K][Fintype J](G:J→Equiv.Perm Ω)
 (P:MvPolynomial Ω K)(hn:P≠0):∃w:Ω→K,∀i,MvPolynomial.eval (w ∘ G i) P≠0:=by
 classical
 let f:J→MvPolynomial Ω K:=fun i=>MvPolynomial.rename (G i) P
 have nz:∀i,f i≠0:=fun i=>fun bad=>hn ((MvPolynomial.rename_eq_zero_iff_of_injective P (G i).injective).mp bad)
 have pn:(∏i:J,f i)≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>nz i)
 obtain ⟨w,hw⟩:∃w:Ω→K,MvPolynomial.eval w (∏i:J,f i)≠0:=by
   by_contra! vanished
   exact pn (MvPolynomial.funext (fun x=>by rw [vanished x,map_zero]))
 have ne:∏i:J,MvPolynomial.eval w (f i)≠0:=by
   simpa only [map_prod] using hw
 refine ⟨w,?_⟩
 intro i
 have one:=Finset.prod_ne_zero_iff.mp ne i (Finset.mem_univ i)
 simpa only [f,MvPolynomial.eval_rename] using one

open RawArbitraryFieldDimensionDec26
/-- All original bilinear equations are still present. The same literal
dependent left/right owner rows are read at their permuted common marks. -/
theorem true_original_full_and_each_physical_owner_unchanged_under_reindex {K:Type}[Field K]
 {a b r:ℕ}(x:Fin r→Fin a→K)(y:Fin r→Fin b→K)(g:Equiv.Perm (Fin r)):
 full (x ∘ g) (y ∘ g)=full x y ∧ ∀i,both (x ∘ g) (y ∘ g) i=both x y (g i):=by
 have fullEq:full (x ∘ g) (y ∘ g)=full x y:=by
   ext F
   constructor
   · intro h
     apply LinearMap.mem_ker.mpr
     funext j
     have h' := congrFun (LinearMap.mem_ker.mp h) (g.symm j)
     simpa only [allmarks,LinearMap.pi_apply,Function.comp_apply,g.apply_symm_apply,Pi.zero_apply] using h'
   · intro h
     apply LinearMap.mem_ker.mpr
     funext j
     have h' := congrFun (LinearMap.mem_ker.mp h) (g j)
     simpa only [allmarks,LinearMap.pi_apply,Function.comp_apply,Pi.zero_apply] using h'
 refine ⟨fullEq,?_⟩
 intro i
 simp only [both,fullEq,Function.comp_apply]

/-- For example I=Fin 11 ⊕ Fin 10, J=Fin 36 × Fin 30 in the original
696 case. To close the true local (13)/(14) suppliers for *all* these
pairs, one successful polynomial open certificate suffices. This theorem
does not assume the predicates themselves at any of the other pairs. -/
theorem one_original_open_6117_chart_on_a_single_ordered_selection_pays_every_sender_and_receiver_property_of_the_same_actual_ambient_and_polars_at_one_joint_list_of_marks
 {K I J:Type}[Field K][Infinite K][Fintype I][Fintype J]{a b r:ℕ}
 (e:I↪Fin r)(target:J→I↪Fin r)
 (Good:Submodule K (Bank K a b)→(I→Submodule K (Bank K a b))→Prop)
 (P:MvPolynomial (Fin r × (Fin a⊕Fin b)) K)(ne:P≠0):
 let X:=fun (w:Fin r × (Fin a⊕Fin b)→K)(t:Fin r)(i:Fin a)=>w (t,.inl i)
 let Y:=fun (w:Fin r × (Fin a⊕Fin b)→K)(t:Fin r)(j:Fin b)=>w (t,.inr j)
 (∀w,MvPolynomial.eval w P≠0→Good (full (X w) (Y w)) (fun i=>both (X w) (Y w) (e i)))→
 ∃w,∀j:J,Good (full (X w) (Y w)) (fun i=>both (X w) (Y w) (target j i)):=by
 classical
 intro X Y chart
 choose g hg using fun j=>one_permutation_of_all_original_marks_carries_any_ordered_distinct_local_selection_to_any_other e (target j)
 let G:=fun j=>Equiv.prodCongr (g j) (Equiv.refl (Fin a⊕Fin b))
 obtain ⟨w,common⟩:=all_relabelled_copies_of_one_nonzero_physical_polynomial_have_a_single_common_marking G P ne
 refine ⟨w,?_⟩
 intro j
 have tested:=chart (w ∘ G j) (common j)
 change Good (full (X w ∘ g j) (Y w ∘ g j)) (fun i=>both (X w ∘ g j) (Y w ∘ g j) (e i)) at tested
 obtain ⟨ambient,owner⟩:=true_original_full_and_each_physical_owner_unchanged_under_reindex (X w) (Y w) (g j)
 simpa only [ambient,owner,hg] using tested
end
end RectangularH3.Gale.GenuineOneChartOnAllFixedLabelsDec27
