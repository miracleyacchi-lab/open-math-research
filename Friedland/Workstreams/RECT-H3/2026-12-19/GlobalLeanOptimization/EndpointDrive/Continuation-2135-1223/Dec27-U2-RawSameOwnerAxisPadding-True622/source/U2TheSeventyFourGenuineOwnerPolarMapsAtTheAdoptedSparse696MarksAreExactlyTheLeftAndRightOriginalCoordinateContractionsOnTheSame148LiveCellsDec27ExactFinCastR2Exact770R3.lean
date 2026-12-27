import U2EveryAnnihilatorOfThe696RealMarksLivesOnThe148OriginalCellsAndTheRemaining74EquationsAreExactlyTheirPhysicalProductEvaluationsWithNoInverseOrGenericityAssumptionDec27ExactFinCastR2Exact770R3
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open scoped BigOperators
noncomputable section
/-- Separate the two literal polar maps for owner k. Neither a generic
dimension statement nor a freely chosen 69×148 matrix is introduced. -/
def actualSparsePolarLeft696(k:Fin 74)(j:Fin 55)(q:Fin 148):K:=
 if j=(livePair q).1 then headX (mark k) (livePair q).2 else 0
def actualSparsePolarRight696(k:Fin 74)(i:Fin 14)(q:Fin 148):K:=
 if i=(livePair q).2 then headY (mark k) (livePair q).1 else 0

private theorem genuine_sum_over_all_physical_cells_of_a_696_annihilator_equals_the_same_weighted_live_148_cell_sum
 (F:Fin 55→Fin 14→K)(w:Fin 55×Fin 14→K)
 (dead:∀t:Fin 622,F (deadPair t).1 (deadPair t).2=0):
 (∑u:Fin 55×Fin 14,w u*F u.1 u.2)=∑q:Fin 148,w (livePair q)*F (livePair q).1 (livePair q).2:=by
 classical
 let s:(Fin 148⊕Fin 622)≃(Fin 55×Fin 14):=(finSumFinEquiv.trans actualCellOrder696).trans finProdFinEquiv.symm
 let T(u:Fin 55×Fin 14):K:=w u*F u.1 u.2
 have eq:=s.sum_comp T
 rw [Fintype.sum_sum_type] at eq
 have zero(t:Fin 622):T (s (.inr t))=0:=by
  change w (deadPair t)*F (deadPair t).1 (deadPair t).2=0
  rw [dead,mul_zero]
 have live(q:Fin 148):T (s (.inl q))=w (livePair q)*F (livePair q).1 (livePair q).2:=rfl
 simpa only [live,zero,Finset.sum_const_zero,add_zero,T] using eq.symm

theorem each_true_polar_equation_on_the_first_seventyfour_original_marks_uses_the_literal_left_and_right_coordinate_contractions_of_the_same_148_native_live_entries_dec27
 (k:Fin 74)(F:Fin 55→Fin 14→K)
 (dead:∀t:Fin 622,F (deadPair t).1 (deadPair t).2=0):
 (∀j:Fin 55,(∑q:Fin 148,actualSparsePolarLeft696 k j q*F (livePair q).1 (livePair q).2)=∑i:Fin 14,headX (mark k) i*F j i) ∧
 (∀i:Fin 14,(∑q:Fin 148,actualSparsePolarRight696 k i q*F (livePair q).1 (livePair q).2)=∑j:Fin 55,headY (mark k) j*F j i):=by
 classical
 constructor
 · intro j
   let w(u:Fin 55×Fin 14):K:=if j=u.1 then headX (mark k) u.2 else 0
   have ht:=genuine_sum_over_all_physical_cells_of_a_696_annihilator_equals_the_same_weighted_live_148_cell_sum F w dead
   change (∑q:Fin 148,w (livePair q)*F (livePair q).1 (livePair q).2)=_
   rw [←ht,Fintype.sum_prod_type]
   simp [w,ite_mul,Finset.sum_ite_irrel]
 · intro i
   let w(u:Fin 55×Fin 14):K:=if i=u.2 then headY (mark k) u.1 else 0
   have ht:=genuine_sum_over_all_physical_cells_of_a_696_annihilator_equals_the_same_weighted_live_148_cell_sum F w dead
   change (∑q:Fin 148,w (livePair q)*F (livePair q).1 (livePair q).2)=_
   rw [←ht,Fintype.sum_prod_type]
   simp [w,ite_mul]
end
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
