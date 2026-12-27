import U4V24EveryActualReceiverVectorNeedsOnlyTheTrueComplementOfAllJointlyIndependentGoodStageRowsDec27
namespace RectangularH3.PaperPencil.V24GroupRowsDec27
open Matrix IntermediateField
open scoped BigOperators Classical
noncomputable section

/-- Original §6.70 parametric group loss, all actual source rows, all
actual receiver vectors, including the bad-stage relation derived from
the real earlier span. The stronger contraction-floor p≥2G+3 permits
a coarser binary good/bad argument: at bad stages we pay the entire
planned row block; good rows are genuinely jointly independent. -/
theorem v24_every_actual_external_group_has_the_native_total_parameter_saving_dec27
 {K E:Type}[Field K][Field E][Algebra K E]{e B C g G p:ℕ}
 (he:0<e)(e3:e≤3)(hg:0<g)(gg:g≤G)(pstrong:2*G+3≤p)
 (P:Finset E)(F:Fin e→Matrix (Fin C) (Fin B) E)
 (Y:Fin g→Fin B→E)(Z:Fin g→Fin C→E)
 (hF:∀ t u v,F t u v∈IntermediateField.adjoin K (P:Set E))
 (hzero:∀ i,(actualRowMatrix he F Y i).mulVec (Z i)=0)
 (minrank:∀ ξ:Fin e→E,ξ≠0→p≤(contraction F ξ).rank):
 ∃Q:Finset E,Q.card≤g*(B+C)-g*(g+e-1) ∧
   (∀ j u,Y j u∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E)) ∧
   (∀ i u,Z i u∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E)) := by
  classical
  let cost:=g+e-1
  let good:=Good he F Y
  let paid(j:Fin g):ℕ:=if good j then B else B-cost
  have costB:cost≤B:=by
    let ξ:Fin e→E:=Pi.single ⟨0,he⟩ 1
    have ne:ξ≠0:=by intro h;have hh:=congrFun h (⟨0,he⟩:Fin e);simp [ξ] at hh
    have rank:=minrank ξ ne
    have width:(contraction F ξ).rank≤B:=by simpa only [Fintype.card_fin] using (contraction F ξ).rank_le_card_width
    change g+e-1≤B
    omega
  let S (n:ℕ):Finset (Fin g):=Finset.univ.filter (fun j=>j.val<n)
  have byStage:∀ n:ℕ,n≤g →
      ∃ Q:Finset E,Q.card≤∑ t∈S n,paid t ∧
        ∀ j:Fin g,j.val<n→∀ u,Y j u∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := by
    intro n
    induction n with
    | zero =>
      intro h
      refine ⟨∅,by simp,?_⟩
      intro j bad;omega
    | succ n ih =>
      intro hn
      obtain ⟨Q,qc,qmem⟩:=ih (by omega)
      let j:Fin g:=⟨n,by omega⟩
      let P' :=P∪Q
      let T:=IntermediateField.adjoin K (P':Set E)
      have fmem : ∀ t u v,F t u v∈T :=
        fun t u v=>IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h) (hF t u v)
      have old : ∀ t:Fin g,t<j→∀ u,Y t u∈T:=fun t h u=>qmem t h u
      have next : ∃ R:Finset E,R.card≤paid j ∧
          ∀ u,Y j u∈IntermediateField.adjoin K ((P'∪R:Finset E):Set E) := by
        by_cases h:good j
        · let R:=Finset.univ.image (Y j)
          refine ⟨R,?_,?_⟩
          · simpa only [paid,if_pos h,R,Finset.card_univ,Fintype.card_fin] using
              (Finset.card_image_le (s:=Finset.univ) (f:=Y j))
          · intro u
            exact IntermediateField.subset_adjoin K _
              (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩))
        · simpa only [paid,if_neg h,cost] using
            actual_bad_original_group_stage_saves_all_its_planned_native_rows_dec27
              he e3 gg pstrong P' F Y j h fmem old minrank
      obtain ⟨R,rc,rmem⟩:=next
      have seteq:S(n+1)=insert j (S n):=by
        ext t
        simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        constructor
        · intro h
          by_cases eq:t.val=n
          · exact Or.inl (Fin.ext eq)
          · exact Or.inr (by omega)
        · rintro (rfl|h)
          · exact Nat.lt_succ_self _
          · omega
      have jnot:j∉S n:=by simp [S,j]
      refine ⟨Q∪R,?_,?_⟩
      · rw [seteq,Finset.sum_insert jnot]
        exact (Finset.card_union_le _ _).trans (by omega)
      · intro t ht u
        by_cases eq:t=j
        · subst t;simpa only [P',Finset.union_assoc] using rmem u
        · have nlt:t.val<n:=by
            have no:t.val≠n:=fun h=>eq (Fin.ext h)
            omega
          apply IntermediateField.adjoin.mono _ _ _ ?_ (qmem t nlt u)
          intro v hv
          rcases Finset.mem_union.mp hv with pMem|qMem
          · exact Finset.mem_union_left _ pMem
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ qMem)
  obtain ⟨QY,ycard,yread⟩:=byStage g le_rfl
  have allS:S g=Finset.univ:=by ext t;simp [S,t.isLt]
  rw [allS] at ycard
  let P' :=P∪QY
  let T:=IntermediateField.adjoin K (P':Set E)
  have allY : ∀ t u,Y t u∈T := fun t u=>yread t t.isLt u
  have allF : ∀ t u v,F t u v∈T :=
    fun t u v=>IntermediateField.adjoin.mono _ _ _ (fun _ h=>Finset.mem_union_left _ h) (hF t u v)
  choose QZ zcard zread using fun i:Fin g=>original_one_group_receiver_uses_only_its_actual_good_row_complement_parameters_dec27
      he P' F Y i (Z i) allF allY (hzero i)
  let Qall:=Finset.univ.biUnion QZ
  let d:=Fintype.card {j:Fin g // good j}
  have dd:d≤g:=by
    simpa only [d,Fintype.card_fin] using Fintype.card_le_of_injective (fun j:{j:Fin g // good j}=>j.1) Subtype.val_injective
  have ybudget:(∑ j:Fin g,paid j)+(g-d)*cost=g*B:=by
    have each (j:Fin g): paid j+(if good j then 0 else cost)=B :=by
      by_cases h:good j <;> simp [paid,h,costB,Nat.sub_add_cancel]
    have sum: (∑ j:Fin g,paid j+(if good j then 0 else cost))=∑ _j:Fin g,B :=
      Finset.sum_congr rfl (fun j _=>each j)
    rw [Finset.sum_add_distrib] at sum
    have lost : (∑ j:Fin g,if good j then 0 else cost)=(g-d)*cost:=by
      have eq (j:Fin g):(if good j then 0 else cost)=(if ¬good j then cost else 0):=by by_cases h:good j <;> simp [h]
      simp_rw [eq,←Finset.sum_filter]
      rw [Finset.sum_const,nsmul_eq_mul]
      have cc : Fintype.card {j:Fin g // ¬good j}=g-d:=by
        rw [Fintype.card_subtype_compl good,Fintype.card_fin];rfl
      rw [← Fintype.card_subtype (fun j:Fin g=>¬ good j),cc]
    rw [lost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    exact sum
  have goodCount : (∑ i:Fin g,Fintype.card (GoodLabels e good i))=d*cost:=by
    simpa only [d,cost,show g+(e-1)=g+e-1 from by omega] using genuine_good_row_count_all_recipients_dec27 (e:=e) good
  have zbudget:(∑ i:Fin g,(QZ i).card)+d*cost≤g*C:=by
    rw [←goodCount,←Finset.sum_add_distrib]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
       Finset.sum_le_sum (s:=Finset.univ) (fun i _=>zcard i)
  have stored:Qall.card≤∑ i:Fin g,(QZ i).card:=Finset.card_biUnion_le
  have qbound:(QY∪Qall).card≤QY.card+Qall.card:=Finset.card_union_le _ _
  have split:(g-d)*cost+d*cost=g*cost:=by
    rw [←Nat.add_mul,Nat.sub_add_cancel dd]
  have eq:g*B+g*C=g*(B+C):=by ring
  refine ⟨QY∪Qall,?_,?_,?_⟩
  · change (QY∪Qall).card≤g*(B+C)-g*cost
    omega
  · intro t u
    apply IntermediateField.adjoin.mono _ _ _ ?_ (allY t u)
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
  · intro i u
    apply IntermediateField.adjoin.mono _ _ _ ?_ (zread i u)
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_union.mp h with pMem|qMem
      · exact Finset.mem_union_left _ pMem
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ qMem)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))

#print axioms v24_every_actual_external_group_has_the_native_total_parameter_saving_dec27
end
end RectangularH3.PaperPencil.V24GroupRowsDec27
