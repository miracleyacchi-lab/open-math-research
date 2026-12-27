import M2PairOfTruePeriodGrids6592135V2
import U2AtAnySubsetOfTheOriginalRankListOnlyTheTruePrivateSenderSurvivorsAndItsOwnSharedQuotientsAreNeededForOnePhysicalGaleBlockBeforeIndependentBlocksAreJoinedDec27
namespace RectangularH3.Gale
open Nodal LinearMap Submodule Module
open scoped BigOperators
noncomputable section
/-- Convert an actual block without selecting a new configuration, row or
slot order, retaining every single nodal equation at all r original marks. -/
theorem u2_reindexing_one_actual_part_at_the_full_original_mark_roster_changes_neither_its_owner_equations_nor_its_true_period_cardinalities_dec27
 {a b r:ℕ}{S J:Type}[Fintype S][Fintype J](slots:S↪Fin r)(G:J→S→ℂ)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(h:GaleDirect slots G px py):
 M2TruePeriodGroup6592135 a b r (Fintype.card J) (Fintype.card S):=by
 classical
 let u:=Fintype.equivFin S
 let v:=Fintype.equivFin J
 let e:=u.symm.toEmbedding.trans slots
 let C:Fin (Fintype.card J)→Fin (Fintype.card S)→ℂ:=fun k i=>G (v.symm k) (u.symm i)
 refine ⟨e,C,px,py,?_⟩
 intro F marks row z
 have hit:=h (fun i=>F (u i)) (fun i=>by simpa only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using marks (u i)) (by
   intro k j i
   have target : (∑z:Fin (Fintype.card S),G k (u.symm z)*F z j i)=0:=by
     simpa only [C,Equiv.symm_apply_apply] using row (v k) j i
   simpa only [Equiv.symm_apply_apply] using (u.sum_comp (fun z=>G k (u.symm z)*F z j i)).trans target)
 simpa only [Equiv.apply_symm_apply] using hit (u.symm z)

theorem u2_all_genuine_physical_paper_6118_conditions_on_just_a_proper_subset_supply_the_old_unequal_group_assembly_at_the_exact_counts_of_those_shared_private_and_sender_marks_dec27
 {a b r:ℕ}{X I Y J P:Type}[Fintype X][Fintype I][Fintype Y][Fintype J][Fintype P]
 (slots:((X×I)⊕(((X×P)⊕Y)×J))↪Fin r)
 (px:Fin r→Fin a→ℂ)(py:Fin r→Fin b→ℂ)(w:X→P→I→ℂ):
 let V:=U2ActualOriginalNodalAmbientAtAllMarksDec27 px py
 let U:=u2_genuine_owner_polar_within_the_fixed_original_nodal_kernel_dec27 px py
 let D:((X×P)⊕Y)→Submodule ℂ V:=fun y=>⨆j:J,U (slots (.inr (y,j)))
 let Z:X→Submodule ℂ (I→V):=fun x=>
  (Submodule.pi Set.univ (fun i=>U (slots (.inl (x,i)))) ⊓ (∑i:I,(LinearMap.proj i:(I→V)→ₗ[ℂ]V)).ker) ⊓
   ⨅p:P,(D (.inl (x,p))).comap (∑i:I,w x p i • (LinearMap.proj i:(I→V)→ₗ[ℂ]V))
 (∀y,∀m:J→V,(∀j,m j∈U (slots (.inr (y,j))))→(∑j,m j)=0→∀j,m j=0)→
 ((∑x,finrank ℂ (Z x))≤∑y:Y,finrank ℂ (V⧸D (.inr y)))→
 (∀x,∀M:Z x,M≠0→∀y:Y,span ℂ (Set.range M.val)⊔D (.inr y)=⊤)→
 M2TruePeriodGroup6592135 a b r (Fintype.card X+(Fintype.card X*Fintype.card P+Fintype.card Y))
   (Fintype.card X*Fintype.card I+(Fintype.card X*Fintype.card P+Fintype.card Y)*Fintype.card J):=by
 classical
 intro V U D Z direct budget good
 obtain ⟨G,hg⟩:=u2_the_real_local_paper_6118_mixed_block_of_any_size_on_a_proper_subset_of_the_existing_rank_roster_is_an_actual_gale_direct_supplier_dec27 slots px py w direct budget good
 simpa only [Fintype.card_sum,Fintype.card_prod] using
   u2_reindexing_one_actual_part_at_the_full_original_mark_roster_changes_neither_its_owner_equations_nor_its_true_period_cardinalities_dec27 slots G px py hg
end
end RectangularH3.Gale
