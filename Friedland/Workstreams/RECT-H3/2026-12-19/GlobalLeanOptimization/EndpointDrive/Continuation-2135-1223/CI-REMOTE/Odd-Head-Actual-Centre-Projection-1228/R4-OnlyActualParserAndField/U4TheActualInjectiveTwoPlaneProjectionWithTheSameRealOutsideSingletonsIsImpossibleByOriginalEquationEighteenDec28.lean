import U4TheActualProjectedTwoHeadOneIndependentSelectedPairTableConsumesExactlyItsTwoCentreRatiosAndNativeSingletonOwnerBillDec28
import U4OneIndependentTableRejectsTheTrueOriginalDiagonalAndCrossEquationsFromTheUnchangedGroupRankWithoutAPayOrRowSupplierDec28
namespace RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
open Matrix IntermediateField V24GroupRowsDec27
open scoped BigOperators Classical
noncomputable section

/-- The exact scalar inequality of original (18), not a premise that a
new group budget can somehow be supplied. The real r−k' outside points
are individual singleton groups, each requiring precisely two parameters
from an injective 2D pencil. The at-most-two projective centre ratios
are charged once. -/
theorem original_equation_eighteen_pays_the_actual_projected_owner_and_at_most_two_centre_parameters_dec28
 {B C t groups r:ℕ}(hb:0<B)(hc:0<C)(bt:t≤B)(ct:t≤C)
 (total:t+groups=r)(rankle:r≤B*C)
 (eighteen:2*(B*C-r)+2≤t*(B+C-2)):
 (2*B*C-t*(B+C))+2≤∑ _i:Fin groups,(1:ℕ)*(2+1-1):=by
 have lo:t*(B+C)≤2*(B*C):=by
   have x:t*C≤B*C:=Nat.mul_le_mul_right C bt
   have y:t*B≤B*C:=by
     calc t*B≤C*B:=Nat.mul_le_mul_right B ct
          _=B*C:=Nat.mul_comm _ _
   rw[Nat.mul_add,two_mul]
   exact Nat.add_le_add y x
 have l:B+C-2+2=B+C:=by omega
 have e:t*(B+C-2)+2*t=t*(B+C):=by
   calc _=t*(B+C-2+2):=by ring
        _=_:=by rw[l]
 have decomp:(B*C-r)+r=B*C:=Nat.sub_add_cancel rankle
 have doubled:2*(B*C-r)+2*r=2*(B*C):=by
   rw[←Nat.mul_add,decomp]
 rw[Nat.mul_assoc]
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
 norm_num
 omega

/-- Genuine §6.129 injective projected pencil at the true original
independent selected table and its original singleton complement.
The exact two centre ratios have already been included in the same
coefficient field, not used to choose a second marked array. The
matrix-normalization and full group-count consumers use prior theorems;
there is no new algebraic-independence, rank, or point supplier here.
The available stronger contraction rank ≥5 suffices and is maintained
on the identical form. -/
theorem the_true_injective_projected_two_plane_and_its_same_owned_slopes_and_real_outside_singletons_contradict_original_eighteen_dec28
 {E:Type}[Field E][Algebra ℂ E]{B C t groups r:ℕ}
 (table:V24LocalActualMarkLabelsDec27 B C t groups (fun _=>1)→E)(ind:AlgebraicIndependent ℂ table)
 (R:Finset E)(rcard:R.card≤2)(s:Fin t→E)(sep:Function.Injective s)
 (sm:∀p,s p∈IntermediateField.adjoin ℂ
    (((Finset.univ.image (fun l:Fin t×(Fin B⊕Fin C)=>table (.inl l)))∪R:Finset E):Set E))
 (hb:0<B)(hc:0<C)(bt:t≤B)(ct:t≤C)(total:t+groups=r)(rankle:r≤B*C)
 (eighteen:2*(B*C-r)+2≤t*(B+C-2))
 (F:Fin 2→Matrix (Fin C) (Fin B) E)(live:F≠0)
 (owned:(∀p d,actualPair (F d) (fun i=>table (.inl (p,.inl i))) (fun j=>table (.inl (p,.inr j)))=0)∧
   (∀(p:Fin t)(w:Fin C→E),actualPair (F 0) (fun i=>table (.inl (p,.inl i))) w+
      s p*actualPair (F 1) (fun i=>table (.inl (p,.inl i))) w=0)∧
   (∀(p:Fin t)(w:Fin B→E),actualPair (F 0) w (fun j=>table (.inl (p,.inr j)))+
      s p*actualPair (F 1) w (fun j=>table (.inl (p,.inr j)))=0))
 (diag:∀i:Fin groups,∀d:Fin 2,
     (∑j:Fin C,(F d).mulVec (fun b=>table (.inr ⟨i,(0,.inl b)⟩)) j*table (.inr ⟨i,(0,.inr j)⟩))=0)
 (minrank:∀ξ:Fin 2→E,ξ≠0→5≤(contraction F ξ).rank):False := by
 classical
 obtain ⟨c,cnz,P,pc,mem⟩:=true_projected_two_head_original_selected_independent_table_pays_its_exact_owner_count_plus_only_two_centre_ratios_dec28
   (fun _=>1) table ind R rcard s sep sm bt ct F live owned
 let G:Fin 2→Matrix (Fin C) (Fin B) E:=fun d j i=>F d j i/c
 have gd (i:Fin groups)(j:Fin 1)(d:Fin 2):
     (∑u:Fin C,(G d).mulVec (fun b=>table (.inr ⟨i,(j,.inl b)⟩)) u*table (.inr ⟨i,(j,.inr u)⟩))=0:=by
   have eq:j=0:=Subsingleton.elim _ _
   subst j
   change (∑u:Fin C,Matrix.mulVec ((fun i j=>F d i j/c):Matrix (Fin C) (Fin B) E) (fun b=>table (.inr ⟨i,(0,.inl b)⟩)) u*table (.inr ⟨i,(0,.inr u)⟩))=0
   rw[original_pair_value_of_the_normalized_candidate_is_exactly_the_same_native_value_divided_by_the_scalar_dec27,diag,zero_div]
 have rk(ξ:Fin 2→E)(h:ξ≠0):5≤(contraction G ξ).rank:=by
   change 5≤(contraction (fun d j i=>F d j i/c) ξ).rank
   rw[original_contraction_rank_is_unchanged_by_the_one_true_nonzero_projective_normalization_dec27 F ξ c cnz]
   exact minrank ξ h
 exact one_original_table_rejects_native_diagonal_and_cross_equations_without_a_group_pay_supplier_dec28 (e := 2) (G := 1) (p := 5) (N := (2*B*C-t*(B+C))+2)
   (by decide) (by decide) (by decide) (fun _=>1) (fun _=>by decide) (fun _=>by decide)
   table ind P pc G mem gd (by intro i j w h;exact (h (Subsingleton.elim _ _)).elim) rk
   (original_equation_eighteen_pays_the_actual_projected_owner_and_at_most_two_centre_parameters_dec28 hb hc bt ct total rankle eighteen)
end
end RectangularH3.PaperPencil.V24ActualThreeHeadPhysicalDec28
