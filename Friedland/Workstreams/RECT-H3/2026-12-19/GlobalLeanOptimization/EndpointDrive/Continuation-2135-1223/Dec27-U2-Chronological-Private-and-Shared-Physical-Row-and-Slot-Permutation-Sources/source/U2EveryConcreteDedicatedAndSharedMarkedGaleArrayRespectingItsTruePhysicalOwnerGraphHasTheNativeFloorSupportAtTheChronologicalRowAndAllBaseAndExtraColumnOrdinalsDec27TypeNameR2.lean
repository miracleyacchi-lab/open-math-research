import U2TheOriginalPrivateAndSharedRowsForEveryHonestFerrerMixedBlockAreInAChronologicalBijectionAndEveryAllowedSharedCoefficientPrecedesItsTrueSenderDec27TypeNameR2
import U2TheTrueChronologicalOrderOfAllPrivateAndSharedRowsAtAnyUnroundedSenderDensityPaysEveryPrefixAndBuildsTheOriginalFloorSupportedBaseAndExtraCoefficientTableAtEveryPositivePrivateCountDec27
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.Gale
noncomputable section
/-- For fixed signed coefficients this is *only* a reindexing of the same
table. A sender's columns may be read by its p designated rows or by any
allowed common receiver; no new coefficients are inserted. All m regular
slots and its one actual extra slot retain their native floor ordinals. -/
theorem u2_reindex_the_very_same_real_mixed_gale_table_into_the_original_floor_support_without_changing_one_of_its_selected_physical_coefficients_dec27
 {V:Type}[Zero V] (x y p m:ℕ)(hx:0<x) :
 let Rows:=((Fin x×Fin (p+1))⊕Fin y)
 let B:=fun i:Fin x=>((i.val+1)*y+(x-1))/x
 let sender:=fun i:Fin x=>(Sum.inl (i,Fin.last p):Rows)
 let prior:=fun (z:Rows)(i:Fin x)=>z=sender i ∨ (∃u:Fin p,z=.inl (i,u.castSucc)) ∨
   ∃j:Fin y,z=.inr j ∧ j.val<B i
 let k:=x*(p+1)+y
 ∃(ρ:Rows≃Fin k)(σ:((Rows×Fin m)⊕Fin x)≃Fin (k*m+x)),
 (∀r u,(σ (.inl (r,u))).val=m*(ρ r).val+u.val) ∧
 (∀i,(σ (.inr i)).val=k*m+i.val) ∧
 ∀A:Rows→((Rows×Fin m)⊕Fin x)→V,
 (∀z r u,A z (.inl (r,u))≠0→z=r ∨ ∃i,r=sender i ∧ prior z i)→
 (∀z i,A z (.inr i)≠0→prior z i)→
 M2FloorSupport2135 k m x (fun z c=>A (ρ.symm z) (σ.symm c)):=by
 classical
 intro Rows B sender prior k
 obtain ⟨ρ,Brow,Hrow,prefix⟩:=
   u2_all_the_actual_shared_and_private_original_rows_form_one_bijection_and_the_shared_prefix_precedes_each_owners_entire_private_block_exactly_dec27 x y p hx
 let σ:((Rows×Fin m)⊕Fin x)≃Fin (k*m+x):=
   (Equiv.sumCongr ((Equiv.prodCongr ρ (Equiv.refl (Fin m))).trans finProdFinEquiv)
      (Equiv.refl (Fin x))).trans finSumFinEquiv
 have base(r:Rows)(u:Fin m):(σ (.inl (r,u))).val=m*(ρ r).val+u.val:=by
   change u.val+m*(ρ r).val=m*(ρ r).val+u.val
   exact Nat.add_comm _ _
 have ex(i:Fin x):(σ (.inr i)).val=k*m+i.val:=by rfl
 refine ⟨ρ,σ,base,ex,?_⟩
 intro A hbase hex
 have past(z:Rows)(i:Fin x)(h:prior z i):(ρ z).val≤(ρ (sender i)).val:=by
   rcases h with rfl|⟨u,rfl⟩|⟨j,rfl,hj⟩
   · exact le_rfl
   · change (ρ (.inl (i,u.castSucc))).val≤(ρ (.inl (i,Fin.last p))).val
     rw [Brow,Brow]
     have hu:=u.isLt
     simp only [Fin.val_castSucc,Fin.val_last]
     omega
   · exact Nat.le_of_lt ((prefix i (Fin.last p) j).mpr hj)
 obtain ⟨schedule,_⟩:=
   u2_the_actual_row_of_each_true_sender_keeps_its_own_extra_column_and_enough_shared_room_after_all_its_preceding_dedicated_receivers_dec27 (p:=p)(y:=y)(t:=0)(s:=0) hx (by simp)
 have floor(i:Fin x):x*(ρ (sender i)).val/k=i.val:=by
   change x*(ρ (.inl (i,Fin.last p))).val/k=i.val
   rw [Brow]
   have e:=(schedule i).2.1
   simpa only [k,B,Fin.val_last,Nat.add_right_comm] using e
 intro z col
 obtain ⟨z,rfl⟩:=ρ.surjective z
 obtain ⟨s,rfl⟩:=σ.surjective col
 simp only [Equiv.symm_apply_apply]
 rcases s with ⟨r,u⟩|i
 · rw [base]
   constructor
   · intro early
     by_contra nz
     have ord:(ρ z).val≤(ρ r).val:=by
       rcases hbase z r u nz with rfl|⟨i,rfl,h⟩
       · exact le_rfl
       · exact past z i h
     have l:=Nat.mul_le_mul_left m ord
     rw [Nat.mul_comm (ρ z).val m] at early
     omega
   · intro inExtra
     have l:=Nat.mul_le_mul_left m (ρ r).isLt
     rw [Nat.mul_succ,Nat.mul_comm m k] at l
     have hu:=u.isLt
     omega
 · rw [ex]
   constructor
   · intro early
     have l:=Nat.mul_le_mul_right m (ρ z).isLt.le
     omega
   · intro _ early
     by_contra nz
     have le:=Nat.div_le_div_right (Nat.mul_le_mul_left x (past z i (hex z i nz))) (c:=k)
     rw [floor i] at le
     omega
end
end RectangularH3.Gale
