import U2EachOriginalDenseOwnerInAnyTwoSpokeRankRosterIsExactlyTheTrueFullPolarRepresentedByOneScalarPerPhysicalColumnWithOnlyTheOtherDenseDifferencesAndItsOwnGroupEquationsDec27OriginalRankR2StrictSeqR3UnitCellR4
import U2OneOriginalIntegerTableForTheWholeTrueTwoSpoke696RankRosterDefinesEveryOneOfTheActualTwentyOneNativeOwnerPolynomialsOnTheSameThirtyFiveByFortyTwoLabelsDec27
import Mathlib.Logic.Equiv.Fin.Basic
namespace RectangularH3.Gale.PhysicalTwoSpoke696Dec27
open TwoSpokePhysicalMarkingDec27 RawArbitraryFieldDimensionDec26
open scoped BigOperators
noncomputable section
/-- Canonical original order: by physical column then by the proper
physical row, skipping precisely that column's second spoke. -/
def originalForbiddenCellEquiv {u b:ℕ}(g:Fin b→Fin (u+1)):
 (Σj:Fin b,{i:Fin (u+1)//i≠g j})≃Fin b×Fin u where
 toFun z:=(z.1,(finSuccAboveEquiv (g z.1)).symm z.2)
 invFun z:=⟨z.1,finSuccAboveEquiv (g z.1) z.2⟩
 left_inv:=by rintro ⟨j,i⟩; simp
 right_inv:=by rintro ⟨j,i⟩; simp
def canonicalOriginalOrder {u b n:ℕ}(g:Fin b→Fin (u+1)):
 Roster n g≃Fin (n+b*u):=
 (Equiv.sumCongr (Equiv.refl _) ((originalForbiddenCellEquiv g).trans finProdFinEquiv)).trans finSumFinEquiv
theorem true_original_dense_rank_label_is_not_permuted {u b n:ℕ}(g:Fin b→Fin (u+1))(s:Fin n):
 (canonicalOriginalOrder g (.inl s)).val=s.val:=rfl
theorem true_original_unit_label_after_the_dense_marks_is_in_the_exact_lexicographic_physical_slot
 {u b n:ℕ}(g:Fin b→Fin (u+1))(j:Fin b)(v:Fin u):
 ((canonicalOriginalOrder (n:=n) g) (.inr ⟨j,finSuccAboveEquiv (g j) v⟩)).val=n+(v.val+u*j.val):=by
 change n+(((finSuccAboveEquiv (g j)).symm ((finSuccAboveEquiv (g j)) v)).val+u*j.val)=_
 rw [Equiv.symm_apply_apply]
def originalLeafAt55(j:Fin 55):Fin 13:=⟨j.val%13,Nat.mod_lt _ (by decide)⟩
def original696Order:Roster 36 originalLeafAt55≃Fin 696:=canonicalOriginalOrder (u:=12) originalLeafAt55
def original696DenseX (K:Type)[Field K](s:Fin 36)(i:Fin 13):K:=(trueX696 s i:K)
def original696DenseY (K:Type)[Field K](s:Fin 36)(j:Fin 55):K:=(trueY696 s j:K)
def fixedOriginal696X (K:Type)[Field K](z:Fin 696):Fin 14→K:=allSpokeX original696Order (original696DenseX K) z
def fixedOriginal696Y (K:Type)[Field K](z:Fin 696):Fin 55→K:=allSpokeY original696Order (original696DenseY K) z
/-- Actual application to every selected dense owner of the SAME original
roster, specialized simultaneously at its fixed integral values. -/
theorem the_actual_twentyone_physical_owners_on_all_696_listed_original_unit_and_dense_marks_are_exactly_their_own_scalar_per_column_with_the_literal_group_and_differences
 (K:Type)[Field K](t:Fin 21)(F:Bank K 14 55):
 F∈both (fixedOriginal696X K) (fixedOriginal696Y K)
   (original696Order (.inl (owner696 t))) ↔
 ∃h:Fin 55→K,F=SpokeTable originalLeafAt55 (original696DenseX K (owner696 t)) h ∧
  (∀i,groupBill originalLeafAt55 (original696DenseY K (owner696 t)) h i=0) ∧
  (∀s:Fin 36,∑j:Fin 55,original696DenseY K s j*((original696DenseX K s (originalLeafAt55 j)-
    original696DenseX K (owner696 t) (originalLeafAt55 j))*h j)=0):=
 original_marked_dense_owner_of_any_two_spoke_native_roster_iff_one_scalar_per_column_its_own_group_budgets_and_the_original_pairwise_mark_differences
 originalLeafAt55 original696Order (original696DenseX K) (original696DenseY K) (owner696 t) F
end
end RectangularH3.Gale.PhysicalTwoSpoke696Dec27
