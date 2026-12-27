import U2EveryTruePostDedicatedSenderDirectionPaysFourteenExactlyWhenEachGenuineDualSectionPassesTheOneOrdinaryOwnerRankAndWeightedPrivateLossTestAtThoseIdenticalMarksDec27RankTypeR2
import U2AllOriginalPositivePrivateRowsAndEveryTrueSharedRowOf6118UseTheirActualOwnedSlotsAndOneUnroundedPencilToGiveTheLiteralGridAtTheVerySameFullRankMarkingDec27
namespace RectangularH3.Gale
open LinearMap Submodule Module
open scoped BigOperators
noncomputable section
/-- The exact §6.118 consumer on original marks with arbitrary p.
All three inputs are finite linear-algebra ranks on the SAME mark list;
the third tests each dual direction of the genuine shared receiver, with
the very same private coefficients as the second. In particular the
rank of a joint private stack need not equal the sum of its per-row ranks. -/
theorem u2_the_genuine_marked_p_positive_mixed_grid_at_all_dimensions_has_an_unrounded_three_rank_test_without_a_supplied_sender_direction_degree_or_guessed_private_rank_dec27
 {a b c r h:ℕ}{X I P Y J:Type}[Fintype X][Fintype I][Fintype P][Fintype Y][Fintype J]
 (hd:h+c=r)(slots:(X×I)⊕(((X×P)⊕Y)×J)≃Fin r)(rows:X⊕((X×P)⊕Y)≃Fin h)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(w:X→P→I→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let T₀:X→I→Submodule ℂ V:=fun x i=>U (slots (.inl (x,i)))
 let D:((X×P)⊕Y)→Submodule ℂ V:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 let A:=(fun T:I→Submodule ℂ V=>Submodule.pi Set.univ T ⊓ (∑i:I,(LinearMap.proj i:(I→V)→ₗ[ℂ]V)).ker)
 let W:X→P→(I→V)→ₗ[ℂ]V:=fun x p=>∑i:I,w x p i • (LinearMap.proj i:(I→V)→ₗ[ℂ]V)
 let stack:∀(x:X)(T:I→Submodule ℂ V),A T→ₗ[ℂ]((p:P)→V⧸D (.inl (x,p))):=
  fun x T=>LinearMap.pi fun p=>(D (.inl (x,p))).mkQ.comp ((W x p).comp (A T).subtype)
 let cost:=(fun (x:X)(T:I→Submodule ℂ V)=>finrank ℂ (stack x T).range + finrank ℂ (⨆i,T i : Submodule ℂ V))
 (∀y,(∑j,finrank ℂ (U (slots (.inr (y,j)))))=finrank ℂ (D y))→
 ((∑x,∑i,finrank ℂ (T₀ x i)) + (∑y:Y,finrank ℂ (D (.inr y))) ≤
   (∑x,cost x (T₀ x)) + Fintype.card Y * finrank ℂ V)→
 (∀x y (l:V→ₗ[ℂ]ℂ),l≠0→D (.inr y)≤l.ker→
   let T:=fun i=>T₀ x i⊓l.ker
   cost x T=∑i,finrank ℂ (T i))→GridSpan a b c r:=by
 classical
 intro V U T₀ D A W stack cost receive bill sections
 let Q:X→Submodule ℂ (I→V):=fun x=>⨅p:P,(D (.inl (x,p))).comap (W x p)
 let Z:=fun x=>A (T₀ x)⊓Q x
 apply u2_the_true_original_gale_grid_is_paid_by_the_actual_private_row_quotients_and_only_the_shared_fourteens_on_their_literal_common_kernel_at_the_same_marks_dec27 hd slots rows px py w
 · intro y
   exact (u2_exact_directness_at_every_marked_owner_of_one_group_iff_its_original_sum_loses_no_dimension_dec27 (fun j:J=>U (slots (.inr (y,j))))).mpr (receive y)
 · have sender(x:X):finrank ℂ (Z x) + cost x (T₀ x)=∑i,finrank ℂ (T₀ x i):=by
     have eq:=u2_all_actual_original_private_rows_remove_exactly_the_rank_of_their_joint_physical_weighted_map_from_the_true_single_sender_and_no_more_dec27
       (T₀ x) (fun p=>D (.inl (x,p))) (w x)
     simpa only [cost, add_assoc] using eq
   have all : (∑x,finrank ℂ (Z x))+(∑x,cost x (T₀ x))=∑x,∑i,finrank ℂ (T₀ x i):=by
     rw [←Finset.sum_add_distrib]
     exact Finset.sum_congr rfl (fun x _=>sender x)
   have quotient : (∑y:Y,finrank ℂ (V⧸D (.inr y)))+(∑y:Y,finrank ℂ (D (.inr y)))=Fintype.card Y * finrank ℂ V:=by
     rw [←Finset.sum_add_distrib]
     simp only [Submodule.finrank_quotient_add_finrank,Finset.sum_const,Finset.card_univ,smul_eq_mul]
   change (∑x,finrank ℂ (Z x))≤∑y:Y,finrank ℂ (V⧸D (.inr y))
   omega
 · intro x M nz y
   exact ((u2_for_an_arbitrary_number_of_original_private_rows_fourteen_on_the_true_postprivate_kernel_is_equivalent_to_the_exact_original_rank_bill_after_every_shared_dual_hyperplane_cut_dec27
     (T₀ x) (fun p=>D (.inl (x,p))) (w x) (D (.inr y))).mpr (sections x y)) M nz
end
end RectangularH3.Gale
