import U2OneNonzeroPhysicalWitnessOfUnroundedFourteenAndItsTrueKernelAndQuotientDimensionsAtOneDisjointOwnerLabellingSuppliesEveryLocalLabelChartByPermutingOnlyTheOriginalRankManyMarksDec27InTrueNodalQuotientR2
import U2TheActualOriginalNoPrivateMixedGridUsesOnlyItsLiteralDirectReceiverGroupsTheTrueSenderBudgetAndEveryFourteenAtOneOriginalListOfRankManyMarksDec27ReusesExactRawArbitraryFieldNodalSpacesR2EntireGroupOnceR3
import EvenDivisorGenericFibre1442
namespace RectangularH3.Gale
open Nodal LinearMap Module RawArbitraryFieldDimensionDec26
open scoped BigOperators
noncomputable section
/-- Reuse a single labelled principal open. No transverse intersection of
Euclidean open subsets is asserted. The same one canonical nonzero polynomial
is renamed along genuine finite permutations of the complete original mark
variables, and their product gives all groups at the SAME physical mark first. -/
theorem u2_every_native_disjoint_grouping_at_a_single_genuine_original_mark_list_has_all_the_exact_pzero_conditions_if_the_one_canonical_original_label_test_holds_generically_dec27
 {a b r t s:ℕ}{I J:Type}[Fintype I][Fintype J](f:(I⊕J)↪Fin r):
 let pay:=fun (u:(I⊕J)↪Fin r) (z:Fin r×(Fin a⊕Fin b)→ℂ)=>
   let x:=fun l i=>z (l,.inl i);let y:=fun l j=>z (l,.inr j)
   U2TrueQuotientPairWithinItsOwnFullMarkedKernelDec27 (full x y)
      (fun i=>both x y (u (.inl i))) (fun j=>both x y (u (.inr j))) t s
 Contact.Generic (pay f)→Contact.Generic (fun z=>∀u,pay u z):=by
 classical
 intro pay initial
 apply Contact.generic_forall
 intro u
 obtain ⟨σ,lands⟩:=Equiv.Perm.exists_extending_pair f u f.injective u.injective
 let map:=Equiv.prodCongr σ (Equiv.refl (Fin a⊕Fin b))
 have pulled:=RectangularH3.EvenDivisor.generic_rename_pull1442 map.toEmbedding initial
 apply pulled.mono
 intro z atOld
 let x:=fun l i=>z (l,.inl i)
 let y:=fun l j=>z (l,.inr j)
 obtain ⟨same,owners⟩:=u2_permuting_only_the_complete_original_rank_list_preserves_its_same_physical_full_kernel_and_every_corresponding_original_double_polar_dec27 x y σ
 change U2TrueQuotientPairWithinItsOwnFullMarkedKernelDec27 (full (x∘σ) (y∘σ))
   (fun i=>both (x∘σ) (y∘σ) (f (.inl i))) (fun j=>both (x∘σ) (y∘σ) (f (.inr j))) t s at atOld
 exact (by simpa only [same,owners,lands] using atOld)
theorem u2_a_single_canonical_beforemarks_native_unrounded_group_test_and_the_original_total_dimension_budget_pay_the_full_genuine_pzero_gale_grid_at_all_dimensions_dec27
 {a b c r h t s:ℕ}{X I Y J:Type}[Fintype X][Fintype I][Fintype Y][Fintype J][Nonempty X][Nonempty Y]
 (hd:h+c=r)(slots:(X×I)⊕(Y×J)≃Fin r)(rows:X⊕Y≃Fin h)
 (fit:Fintype.card X*t≤Fintype.card Y*s)(f:(I⊕J)↪Fin r)
 (one:Contact.Generic (fun z:Fin r×(Fin a⊕Fin b)→ℂ=>
   let x:=fun l i=>z (l,.inl i);let y:=fun l j=>z (l,.inr j)
   U2TrueQuotientPairWithinItsOwnFullMarkedKernelDec27 (full x y)
      (fun i=>both x y (f (.inl i))) (fun j=>both x y (f (.inr j))) t s)):
 GridSpan a b c r:=by
 classical
 obtain ⟨z,all⟩:=(u2_every_native_disjoint_grouping_at_a_single_genuine_original_mark_list_has_all_the_exact_pzero_conditions_if_the_one_canonical_original_label_test_holds_generically_dec27 f one).nonempty
 let px:=fun l i=>z (l,.inl i)
 let py:=fun l j=>z (l,.inr j)
 let A:=full px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let Z:X→Submodule ℂ (I→A):=fun x=>Submodule.pi Set.univ (fun i=>U (slots (.inl (x,i)))) ⊓ (∑i:I,(LinearMap.proj i:(I→A)→ₗ[ℂ]A)).ker
 let D:Y→Submodule ℂ A:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 let group (x:X)(y:Y):(I⊕J)↪Fin r:=
   ⟨fun v=>slots (v.elim (fun i=>.inl (x,i)) (fun j=>.inr (y,j))),by
     intro v w h'
     have rel:=slots.injective h'
     rcases v with i|j <;>rcases w with k|l <;>simp_all⟩
 let x0:X:=Classical.choice inferInstance
 let y0:Y:=Classical.choice inferInstance
 have sr(x):finrank ℂ (Z x)=t:=(all (group x y0)).1
 have qr(y):finrank ℂ (A⧸D y)=s:=(all (group x0 y)).2.1
 apply u2_the_genuine_nodal_mixed_original_gale_grid_is_paid_by_only_its_actual_receiver_directness_exact_joint_budget_and_the_original_postmark_nonincidence_dec27 hd slots rows px py
 · intro y;exact (all (group x0 y)).2.2.1
 · change (∑x,finrank ℂ (Z x))≤∑y,finrank ℂ (A⧸D y)
   simpa only [sr,qr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using fit
 · intro x M nz y;exact (all (group x y)).2.2.2 M nz
end
end RectangularH3.Gale
