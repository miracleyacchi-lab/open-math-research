import FBPair5ProjectedPhysical
import FBIntegerAugmentation

/- Actual projected onto and full ambient interpolation for hard original
   pair5, using the symbolic class solve and literal private arm readings.
   It needs no modular inverse, no separate new rank computation. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K:Type*} [Field K]

/-- Choose actual ordinary and private coefficients independently by
    color, then combine the two owner0 extras at their assigned groups. -/
theorem pair5_actual_projected_onto (T:Matrix Pair5Targets (Fin 6) K):
    ∃ l:Pair5Directions→K,
      (∑h,l h•(pair5J*outer (pair5DirV h) (pair5DirW h)*(receiverSelect pair5ReceiverSelect).transpose))=T := by
  classical
  let T1:Fin 5→Fin 6→K:=fun g i=>T (.inl g) i
  let T2:Fin 5→Fin 6→K:=fun g i=>T (.inr (.inl g)) i
  let T3:Fin 4→Fin 6→K:=fun g i=>T (.inr (.inr g)) i
  obtain ⟨o1,p1,e1,h1⟩:=pair5_color_projected_exact T1
  obtain ⟨o2,p2,e2,h2⟩:=pair5_color_projected_exact T2
  obtain ⟨o3,p3,h3⟩:=pair5_third_projected_exact T3
  let ord:Pair5Rows→K:=Sum.elim o1 (Sum.elim o2 o3)
  let priv:Fin 3→Fin 6→K:=fun c=>if c=0 then p1 else if c=1 then p2 else p3
  let extra:Bool→K:=fun b=>if b then e2 else e1
  let l:Pair5Directions→K:=Sum.elim ord (Sum.elim (fun ci=>priv ci.1 ci.2) extra)
  refine ⟨l,?_⟩
  have privSum (g:Pair5Targets) (i:Fin 6):
      (∑ ci:Fin 3×Fin 6,priv ci.1 ci.2*((if pair5TargetColor g=ci.1 then 1 else 0)*(if i=ci.2 then 1 else 0)))=
       priv (pair5TargetColor g) i := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (pair5TargetColor g)]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  have eSum1 (g:Fin 5) (i:Fin 6):
      (∑ b:Bool,extra b*((if (Sum.inl g:Pair5Targets)=pair5ExtraGroup b then 1 else 0)*(if i=0 then 1 else 0)))=
       if g=4∧i=0 then e1 else 0 := by
    rw [Finset.sum_eq_single false]
    · by_cases hg:g=4 <;> by_cases hi:i=0 <;> simp [extra,pair5ExtraGroup,hg,hi]
    · intro b _ hb;cases b <;> simp_all [extra,pair5ExtraGroup]
    · simp
  have eSum2 (g:Fin 5) (i:Fin 6):
      (∑ b:Bool,extra b*((if (Sum.inr (Sum.inl g):Pair5Targets)=pair5ExtraGroup b then 1 else 0)*(if i=0 then 1 else 0)))=
       if g=4∧i=0 then e2 else 0 := by
    rw [Finset.sum_eq_single true]
    · by_cases hg:g=4 <;> by_cases hi:i=0 <;> simp [extra,pair5ExtraGroup,hg,hi]
    · intro b _ hb;cases b <;> simp_all [extra,pair5ExtraGroup]
    · simp
  have eSum3 (g:Fin 4) (i:Fin 6):
      (∑ b:Bool,extra b*((if (Sum.inr (Sum.inr g):Pair5Targets)=pair5ExtraGroup b then 1 else 0)*(if i=0 then 1 else 0)))=0 := by
    apply Finset.sum_eq_zero
    intro b _
    cases b <;> simp [pair5ExtraGroup]
  ext g i
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pair5_projected_column,Pair5Directions,
    Fintype.sum_sum_type,l,Sum.elim_inl,Sum.elim_inr]
  rw [privSum]
  rcases g with g|(g|g)
  · rw [eSum1]
    have h:=h1 g i
    simp only [Pair5Rows,Fintype.sum_sum_type,ord,Sum.elim_inl,Sum.elim_inr,pair5RowGroup,pair5XMark,
      Sum.inl.injEq,Sum.inl_ne_inr,if_false,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,
      pair5TargetColor,priv,if_pos rfl] at *
    have hp (j:VarGroupRow Pair5Nonbase):
      (if g=j.1 then (1:K) else 0)*(if pair5Rep j.1 i=pair5ReadClass j then 1 else 0)=
        if g=j.1∧pair5Rep g i=pair5ReadClass j then 1 else 0 := by
      by_cases hg:g=j.1
      · rw [←hg];simp
      · simp [hg]
    simp_rw [hp]
    simpa only [T1,add_assoc] using h
  · rw [eSum2]
    have h:=h2 g i
    simp only [Pair5Rows,Fintype.sum_sum_type,ord,Sum.elim_inl,Sum.elim_inr,pair5RowGroup,pair5XMark,
      Sum.inr.injEq,Sum.inl.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,if_false,zero_mul,mul_zero,
      Finset.sum_const_zero,zero_add,add_zero,pair5TargetColor,priv] at *
    have hp (j:VarGroupRow Pair5Nonbase):
      (if g=j.1 then (1:K) else 0)*(if pair5Rep j.1 i=pair5ReadClass j then 1 else 0)=
        if g=j.1∧pair5Rep g i=pair5ReadClass j then 1 else 0 := by
      by_cases hg:g=j.1
      · rw [←hg];simp
      · simp [hg]
    simp_rw [hp]
    simpa [T2,add_assoc] using h
  · rw [eSum3]
    have h:=h3 g i
    simp only [Pair5Rows,Fintype.sum_sum_type,ord,Sum.elim_inl,Sum.elim_inr,pair5RowGroup,pair5XMark,
      Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,if_false,zero_mul,mul_zero,
      Finset.sum_const_zero,zero_add,add_zero,pair5TargetColor,priv] at *
    have hp (j:VarGroupRow Pair5ThirdNonbase):
      (if g=j.1 then (1:K) else 0)*(if pair5ThirdRep j.1 i=pair5ReadThirdClass j then 1 else 0)=
        if g=j.1∧pair5ThirdRep g i=pair5ReadThirdClass j then 1 else 0 := by
      by_cases hg:g=j.1
      · rw [←hg];simp
      · simp [hg]
    simp_rw [hp]
    simpa [T3,add_assoc] using h

/-- True local ambient augmented interpolation for original pair5. It
    uses the real width4 source factors, the complementary pure singleton
    radials, and exactly the physically allowed 91 real columns. -/
theorem pair5_actual_augmented :
    letI:Fintype (Unselected pair5ReceiverSelect):=Fintype.ofFinite _
    ∀ T:Matrix Pair5Rows (Fin 25) K,
      ∃ U:Matrix Pair5Tails (Fin 25) K,
      ∃ V:Matrix Pair5Rows (Unselected pair5ReceiverSelect) K,
      ∃ l:Pair5Directions→K,
        pair5A0*U+V*(receiverRadial pair5ReceiverSelect).transpose+
          (∑h,l h•outer (pair5DirV h) (pair5DirW h))=T := by
  classical
  dsimp only
  letI:Fintype (Unselected pair5ReceiverSelect):=Fintype.ofFinite _
  apply augmented_surjective pair5A0 (receiverRadial pair5ReceiverSelect).transpose pair5J (receiverSelect pair5ReceiverSelect)
  · exact pair5_kernel_exact
  · intro z hz
    simpa only [Matrix.transpose_transpose] using receiver_coordinate_kernel pair5ReceiverSelect z hz
  · exact receiverSelect_onto pair5ReceiverSelect
  · exact pair5_actual_projected_onto

/-- Exact physical counts of the original source and selected true free
    product cell labels. These are cardinality checks, not rank tests. -/
theorem pair5_rows_exact:Fintype.card Pair5Rows=71:=by
  simp only [Pair5Rows,Fintype.card_sum,pair5_row_count,pair5_third_row_count]
  decide +kernel

theorem pair5_free_exact:Fintype.card Pair5Tails=57:=by
  simp only [Pair5Tails,Fintype.card_sum,pair5_tail_count,pair5_third_tail_count]
  decide +kernel

#print axioms pair5_actual_projected_onto
#print axioms pair5_actual_augmented
#print axioms pair5_rows_exact
#print axioms pair5_free_exact
end
end RectangularH3.FBOriginalV24
