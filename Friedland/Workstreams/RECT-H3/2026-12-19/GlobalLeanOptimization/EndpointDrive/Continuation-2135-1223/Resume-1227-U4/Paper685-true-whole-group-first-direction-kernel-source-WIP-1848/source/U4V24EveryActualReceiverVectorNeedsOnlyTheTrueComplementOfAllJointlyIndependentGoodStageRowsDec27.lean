import U4V24ActualBadStageSavesAnEntireOriginalGroupRowBudgetWithNoAbstractRelationSupplierDec27
import U4OriginalAllGoodStageRowsAreIndependentlyPaidOverTheTrueEarlierRowSpanDec27
namespace RectangularH3.PaperPencil.V24GroupRowsDec27
open Matrix IntermediateField Submodule Module
open scoped BigOperators Classical
noncomputable section

abbrev AllLabels (e:ℕ){g:ℕ}(i:Fin g) := Σ j:Fin g,Fin (rows e i j)

def actualRowMatrix {E:Type}[Field E]{e B C g:ℕ}
 (he:0<e)(F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)(i:Fin g):
 Matrix (AllLabels e i) (Fin C) E :=
 fun t=>rowVector he F Y i t.1 t.2

/-- Good stages of this SAME physical group, with independence modulo
ALL earlier source rows, give exact rows in each actual receiver's
native matrix. -/
theorem original_group_receiver_rank_contains_all_jointly_good_stage_rows_dec27
    {E:Type}[Field E]{e B C g:ℕ}(he:0<e)
    (F:Fin e→Matrix (Fin C) (Fin B) E)(Y:Fin g→Fin B→E)(i:Fin g):
    Fintype.card (GoodLabels e (Good he F Y) i)≤(actualRowMatrix he F Y i).rank := by
  classical
  let A:=actualRowMatrix he F Y i
  let S:=Submodule.span E (Set.range A.row)
  let GoodG:=Good he F Y
  have prev (j k:Fin g)(lt:j<k)(t:Fin (rows e i j)):
     rowVector he F Y i j t∈priorSpan he F Y i k:=
    Submodule.subset_span ⟨⟨⟨j,lt⟩,t⟩,rfl⟩
  have goodInd := RectangularH3.PaperPencil.v24_all_actual_rows_of_every_good_stage_are_jointly_linearly_independent_dec27
       (rows e i) (rowVector he F Y i) (priorSpan he F Y i) prev GoodG
       (fun j hj=>hj i)
  let read (t:GoodLabels e GoodG i):S:=
    ⟨rowVector he F Y i t.1.1 t.2,Submodule.subset_span ⟨⟨t.1.1,t.2⟩,rfl⟩⟩
  have ind:LinearIndependent E read:=LinearIndependent.of_comp S.subtype goodInd
  have m:=ind.fintype_card_le_finrank
  exact m.trans_eq A.rank_eq_finrank_span_row.symm

/-- Recover EACH actual receiver z from the same previous parameter
field, with exactly its own full jointly independent good-row count
subtracted. The zero right hand side is the original real diagonal and
cross annihilator condition, not a synthetic certificate. -/
theorem original_one_group_receiver_uses_only_its_actual_good_row_complement_parameters_dec27
 {K E:Type}[Field K][Field E][Algebra K E]{e B C g:ℕ}
 (he:0<e)(P:Finset E)(F:Fin e→Matrix (Fin C) (Fin B) E)
 (Y:Fin g→Fin B→E)(i:Fin g)(Z:Fin C→E)
 (hF:∀ t u v,F t u v∈IntermediateField.adjoin K (P:Set E))
 (hY:∀ j v,Y j v∈IntermediateField.adjoin K (P:Set E))
 (hzero:(actualRowMatrix he F Y i).mulVec Z=0):
 ∃Q:Finset E,
    Q.card+Fintype.card (GoodLabels e (Good he F Y) i)≤C ∧
    ∀u,Z u∈IntermediateField.adjoin K ((P∪Q:Finset E):Set E) := by
  classical
  let A:=actualRowMatrix he F Y i
  let m:=Fintype.card (AllLabels e i)
  let ix:Fin m≃AllLabels e i := (Fintype.equivFin _).symm
  let A' : Matrix (Fin m) (Fin C) E:=A.submatrix ix _root_.id
  have rank:A'.rank=A.rank:=A.rank_submatrix ix (Equiv.refl _)
  have mem (j:Fin m)(u:Fin C):A' j u∈IntermediateField.adjoin K (P:Set E):=by
    change rowVector he F Y i (ix j).1 (ix j).2 u∈_
    unfold rowVector
    split <;> apply (IntermediateField.adjoin K (P:Set E)).sum_mem <;>
      intro v _ <;> exact (IntermediateField.adjoin K (P:Set E)).mul_mem (hF _ _ _) (hY _ _)
  have zero : A'.mulVec Z=0 := by
    funext j
    exact congrFun hzero (ix j)
  obtain ⟨Q,qc,qmem⟩:=
     RectangularH3.PaperPencil.v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27
      P A' Z 0 zero mem (fun _=> (IntermediateField.adjoin K (P:Set E)).zero_mem)
  have hGood:=original_group_receiver_rank_contains_all_jointly_good_stage_rows_dec27 he F Y i
  have hC:A.rank≤C:=by simpa only [Fintype.card_fin] using A.rank_le_card_width
  rw [rank] at qc
  exact ⟨Q,by omega,qmem⟩

#print axioms original_group_receiver_rank_contains_all_jointly_good_stage_rows_dec27
#print axioms original_one_group_receiver_uses_only_its_actual_good_row_complement_parameters_dec27
end
end RectangularH3.PaperPencil.V24GroupRowsDec27
