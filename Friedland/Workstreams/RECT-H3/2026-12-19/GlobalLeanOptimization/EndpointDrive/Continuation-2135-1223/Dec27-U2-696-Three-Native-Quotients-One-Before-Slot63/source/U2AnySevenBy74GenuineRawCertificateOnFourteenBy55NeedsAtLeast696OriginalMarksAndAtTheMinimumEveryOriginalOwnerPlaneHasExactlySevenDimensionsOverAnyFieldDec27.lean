import U2EachActualOwnerCostsAtMostTheOriginalAPlusBMinusTwoOnTheSharedMarkAnnihilatorEvenAtDegenerateFiniteFieldMarksDec26R5
namespace RectangularH3.Backwards107.YearEnd
open RectangularH3.Gale RectangularH3.Gale.RawArbitraryFieldDimensionDec26 Module LinearMap Submodule
open scoped BigOperators
noncomputable section
/-- Independent of c, the critical-rank formula, the prime, genericity, or
the candidate marking. The 74-by-seven physical configuration really is
minimal: at r=696 all 74 actual owner planes must have exactly 7
dimensions inside the same 74-dimensional actual global kernel. -/
theorem every_genuine_seven_by_74_raw_period_on_original_14_by_55_marks_over_any_field_forces_the_critical_minimum_and_all_74_exact_owner_dimensions_at_that_minimum_dec27
 {K:Type*}[Field K]{r:Nat}(e:Fin 74↪Fin r)(G:Fin 7→Fin 74→K)
 (x:Fin r→Fin 14→K)(y:Fin r→Fin 55→K)(raw:RawFieldDirect2135 e G x y):
 finrank K (full x y)≤74 ∧ 696≤r ∧
 (r=696→finrank K (full x y)=74 ∧ ∀i:Fin 74,finrank K (both x y (e i))=7):=by
 classical
 let D:=finrank K (full x y)
 let U(i:Fin 74):=finrank K (both x y (e i))
 have row(i:Fin 74):D≤U i+67:=each_actual_marked_raw_owner_costs_at_most_the_true_seam_inside_the_actual_global_rank_annihilator_dec26 (by decide) (by decide) x y (e i)
 have sumUpper:(∑i:Fin 74,U i)≤7*D:=true_raw_original_field_imposes_its_actual_summed_owner_dimensions_inside_the_same_global_mark_annihilator_dec26 e G x y raw
 have sumLower:74*D≤(∑i:Fin 74,U i)+74*67:=by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib] using Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin 74)))=>row i)
 have upper:D≤74:=by omega
 have rank:=(allmarks x y).finrank_range_add_finrank_ker
 have size:finrank K (Bank K 14 55)=770:=by
  rw [show finrank K (Bank K 14 55)=∑_i:Fin 55,finrank K (Fin 14→K) from Module.finrank_pi_fintype K]
  simp
 have rmax:finrank K (range (allmarks x y))≤r:=by simpa using Submodule.finrank_le (range (allmarks x y))
 change finrank K (range (allmarks x y))+D=finrank K (Bank K 14 55) at rank
 rw [size] at rank
 refine ⟨upper,by omega,?_⟩
 intro atMin
 have d:D=74:=by omega
 refine ⟨d,?_⟩
 have each(i:Fin 74):7≤U i:=by have h:=row i;omega
 have spl(i:Fin 74):U i=7+(U i-7):=by have h:=each i;omega
 have all:(∑i:Fin 74,U i)=74*7+∑i:Fin 74,(U i-7):=by
  calc _=∑i:Fin 74,(7+(U i-7)):=Finset.sum_congr rfl fun i _=>spl i
       _=_:=by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
 have no:(∑i:Fin 74,(U i-7))=0:=by omega
 intro i
 have h:=Finset.single_le_sum (f:=fun j:Fin 74=>U j-7) (s:=Finset.univ) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
 change U i=7
 have low:=each i
 omega
end
end RectangularH3.Backwards107.YearEnd
