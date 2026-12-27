import U4OriginalGrouped132SameWitnessFourFreeRowsDec27
namespace RectangularH3.Backwards107
open scoped BigOperators
set_option maxHeartbeats 2500000
/-- At the new 51-by-57-by-848 true rank top, count low-sender edges and
heavy-receiver vertices jointly on the SAME original cyclic word. A heavy
vertex can be incident with only two such edges. Remove those edges before
using the residual mass. No permutation/owner enumeration. -/
theorem original_grouped132_misses_the_51_57_848_perfect_rank_by_linked_edge_vertex_counts_dec27:
 ¬thirdExactGroupedHit0031 51 57 848:=by
 classical
 intro hit
 obtain ⟨M,n,d,A,tot,four,rows,degree,under,pay⟩:=
   old_grouped_132_with_four_true_slack_margins_supplies_the_same_witness_with_four_free_rows_at_every_recipient_dec27
     (a:=51) (b:=57) (c:=848) (r:=2584) (s:=0) hit
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 let N:=finRotate 51
 let h (i:Fin 51):ℕ:=57-M i
 let z (i:Fin 51):ℕ:=h i-4
 have h4(i:Fin 51):4≤h i:=by dsimp[h];have :=four i;omega
 have zsum:(∑i:Fin 51,z i)=119:=by
   have eq(i:Fin 51):z i+4+M i=57:=by dsimp[z,h];have :=four i;omega
   have H:(∑i:Fin 51,(z i+4+M i))=(∑_:Fin 51,(57:ℕ)):=Finset.sum_congr rfl (fun i _=>eq i)
   simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,tot] at H
   omega
 let G:=Finset.univ.filter (fun i:Fin 51=>44≤h i)
 let C:Finset (Fin 51):=Finset.univ\G
 let D:=Finset.univ.filter (fun i:Fin 51=>(d i).val+1<44)
 let D0:=D.filter (fun i=>i∉G ∧ N i∉G)
 have heavy:40*G.card≤∑i∈G,z i:=by
   calc
     _=(∑i∈G,(40:ℕ)):=by simp[Nat.mul_comm]
     _≤_:=Finset.sum_le_sum (fun i hi=>by
       have hg:44≤h i:=(Finset.mem_filter.mp hi).2
       dsimp[z];omega)
 have massC:(∑i∈C,z i)+(∑i∈G,z i)=119:=by
   change (∑i∈(Finset.univ\G),z i)+(∑i∈G,z i)=119
   rw[Finset.sum_sdiff (Finset.subset_univ G)]
   exact zsum
 have gm:40*G.card≤119:=by omega
 have sub1:D0⊆C:=by
   intro i hi
   exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
 have sub2:D0.map N.toEmbedding⊆C:=by
   intro i hi
   obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
   exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.2⟩
 have lowEach(i:Fin 51)(hi:i∈D0):7≤z i+z (N i):=by
   have H:(d i).val+1<44:=(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
   have deg:=degree i
   change 57-M (N i)+(d i).val=M i at deg
   have lo:=four i
   have lo':=four (N i)
   dsimp[z,h]
   omega
 have lowPay:7*D0.card≤∑i∈D0,(z i+z (N i)):=by
   calc
     _=(∑i∈D0,(7:ℕ)):=by simp[Nat.mul_comm]
     _≤_:=Finset.sum_le_sum (fun i hi=>lowEach i hi)
 have lowUpper:(∑i∈D0,(z i+z (N i)))≤2*(∑i∈C,z i):=by
   have a0:(∑i∈D0,z i)≤∑i∈C,z i:=Finset.sum_le_sum_of_subset_of_nonneg sub1 (fun _ _ _=>Nat.zero_le _)
   have a1:(∑i∈D0,z (N i))≤∑i∈C,z i:=by
     calc
       _=(∑i∈D0.map N.toEmbedding,z i):=(Finset.sum_map D0 N.toEmbedding z).symm
       _≤_:=Finset.sum_le_sum_of_subset_of_nonneg sub2 (fun _ _ _=>Nat.zero_le _)
   rw[Finset.sum_add_distrib,two_mul]
   exact Nat.add_le_add a0 a1
 have cover:D⊆(D0∪G)∪G.map N.symm.toEmbedding:=by
   intro i hi
   by_cases g:i∈G
   · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr g)))
   by_cases ng:N i∈G
   · have z:i∈G.map N.symm.toEmbedding:=Finset.mem_map.mpr ⟨N i,ng,N.symm_apply_apply i⟩
     exact Finset.mem_union.mpr (Or.inr z)
   · have h0:i∈D0:=Finset.mem_filter.mpr ⟨hi,g,ng⟩
     exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h0)))
 have dcard:D.card≤D0.card+2*G.card:=by
   have p:=Finset.card_le_card cover
   have q:=Finset.card_union_le (D0∪G) (G.map N.symm.toEmbedding)
   have t:=Finset.card_union_le D0 G
   rw[Finset.card_map] at q
   omega
 have linked:7*D.card+66*G.card≤238:=by omega
 let e (g:Fin 51):ℕ:=848-(M g+M (N.symm g))
 have ep(g:Fin 51):0<e g:=by
   change 0<848-(M g+M (N.symm g))
   exact Nat.sub_pos_of_lt (show M g+M (N.symm g)<848 from under g)
 have ec(g:Fin 51):e g≤848:=Nat.sub_le _ _
 have cap:=every_actual_132_owner_roster_is_bounded_by_low_sender_count_and_true_heavy_receiver_count_dec26
   (H:=44) M d A e tot rows (fun i=>by have :=four i;omega) ep ec (by decide) pay
 change 2584≤D.card*57+G.card*848 at cap
 omega
#check @original_grouped132_misses_the_51_57_848_perfect_rank_by_linked_edge_vertex_counts_dec27
#print axioms original_grouped132_misses_the_51_57_848_perfect_rank_by_linked_edge_vertex_counts_dec27
end RectangularH3.Backwards107
