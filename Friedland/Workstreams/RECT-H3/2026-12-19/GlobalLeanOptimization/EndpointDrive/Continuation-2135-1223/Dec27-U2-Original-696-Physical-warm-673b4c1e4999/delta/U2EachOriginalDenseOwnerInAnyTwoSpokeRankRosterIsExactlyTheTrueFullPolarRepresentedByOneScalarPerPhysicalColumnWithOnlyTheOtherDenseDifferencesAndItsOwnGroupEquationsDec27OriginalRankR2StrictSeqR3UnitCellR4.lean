import U2InEveryOriginalTwoSpokePhysicalMarkingEachDenseOwnersTwoPolarRowsAndAllOtherRankMarksAreExactlyThirteenTypeGroupSumsAndTheTrueMarkedDifferencesWithNoSevenPlaneSupplierDec27OriginalRankR2StrictSeqR3
namespace RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
open RawArbitraryFieldDimensionDec26 LinearMap
open scoped BigOperators
noncomputable section
abbrev Roster {a b:ℕ}(n:ℕ)(g:Fin b→Fin a):=Fin n ⊕ (Σj:Fin b,{i:Fin a // i≠g j})
def allSpokeX {K:Type}[Field K]{a b n r:ℕ}{g:Fin b→Fin a}
 (e:Roster n g≃Fin r)(X:Fin n→Fin a→K)(t:Fin r):Fin (a+1)→K:=
 (e.symm t).elim (fun s=>firstDense (X s)) (fun ji=>Pi.single ji.2.val.succ 1)
def allSpokeY {K:Type}[Field K]{a b n r:ℕ}{g:Fin b→Fin a}
 (e:Roster n g≃Fin r)(Y:Fin n→Fin b→K)(t:Fin r):Fin b→K:=
 (e.symm t).elim (fun s=>Y s) (fun ji=>Pi.single ji.1 1)
/-- Exact equivalence with the honest ORIGINAL allmarks, both left/right
owner polars and the correct position of each one of the r rank labels.
The arrays on the right have N-1 independent candidate difference rows
(the owner's own difference is automatically 0) and a group rows. -/
theorem original_marked_dense_owner_of_any_two_spoke_native_roster_iff_one_scalar_per_column_its_own_group_budgets_and_the_original_pairwise_mark_differences
 {K:Type}[Field K]{a b n r:ℕ}(g:Fin b→Fin a)(e:Roster n g≃Fin r)
 (X:Fin n→Fin a→K)(Y:Fin n→Fin b→K)(t:Fin n)(F:Bank K (a+1) b):
 F∈both (allSpokeX e X) (allSpokeY e Y) (e (.inl t)) ↔
 ∃h:Fin b→K,F=SpokeTable g (X t) h ∧
   (∀i:Fin a,groupBill g (Y t) h i=0) ∧
   (∀s:Fin n,∑j:Fin b,Y s j*((X s (g j)-X t (g j))*h j)=0):=by
 classical
 have each(F:Bank K (a+1) b):F∈full (allSpokeX e X) (allSpokeY e Y) ↔
     ∀z:Fin r,point (allSpokeX e X z) (allSpokeY e Y z) F=0:=by
   constructor
   · intro h z
     exact congrFun (LinearMap.mem_ker.mp h) z
   · intro h
     exact LinearMap.mem_ker.mpr (funext h)
 constructor
 · intro mem
   have all:=(each F).mp mem.1
   have out:∀j i,i≠g j→F j i.succ=0:=by
     intro j i h
     have eq:=all (e (.inr ⟨j,⟨i,h⟩⟩))
     simpa only [allSpokeX,allSpokeY,Equiv.symm_apply_apply,Sum.elim_inr,one_original_unit_pair_is_exactly_its_one_physical_cell] using eq
   have lft:∀j,leftAt (firstDense (X t)) j F=0:=by
     intro j
     have eq:=congrFun (LinearMap.mem_ker.mp mem.2.1) j
     simpa only [allSpokeX,Equiv.symm_apply_apply,Sum.elim_inl,LinearMap.pi_apply,Pi.zero_apply] using eq
   let h:=fun j=>F j (g j).succ
   have representation:F=SpokeTable g (X t) h:=real_spoke_owner_reconstructed_from_its_single_surviving_scalar_per_column g _ F out lft
   refine ⟨h,representation,?_,?_⟩
   · intro i
     have eq:=congrFun (LinearMap.mem_ker.mp mem.2.2) i.succ
     simpa only [allSpokeY,Equiv.symm_apply_apply,Sum.elim_inl,LinearMap.pi_apply,representation,proper_dense_right_spoke,Pi.zero_apply] using eq
   · intro s
     have eq:=all (e (.inl s))
     simpa only [allSpokeX,allSpokeY,Equiv.symm_apply_apply,Sum.elim_inl,representation,dense_other_original_mark] using eq
 · rintro ⟨h,rfl,own,other⟩
   refine ⟨(each _).mpr ?_,LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
   · intro z
     obtain ⟨z,rfl⟩:=e.surjective z
     rcases z with s|⟨j,i,hi⟩
     · simpa only [allSpokeX,allSpokeY,Equiv.symm_apply_apply,Sum.elim_inl,dense_other_original_mark] using other s
     · simp only [allSpokeX,allSpokeY,Equiv.symm_apply_apply,Sum.elim_inr,one_original_unit_pair_is_exactly_its_one_physical_cell]
       exact if_neg hi
   · funext j
     simp only [LinearMap.pi_apply,allSpokeX,Equiv.symm_apply_apply,Sum.elim_inl,dense_left_spoke,sub_self,zero_mul,Pi.zero_apply]
   · funext i
     refine Fin.cases ?_ (fun i=>?_) i
     · simp only [LinearMap.pi_apply,allSpokeY,Equiv.symm_apply_apply,Sum.elim_inl,hub_dense_right_spoke,own,mul_zero,Finset.sum_const_zero,neg_zero,Pi.zero_apply]
     · simpa only [LinearMap.pi_apply,allSpokeY,Equiv.symm_apply_apply,Sum.elim_inl,proper_dense_right_spoke,Pi.zero_apply] using own i
end
end RectangularH3.Gale.TwoSpokePhysicalMarkingDec27
