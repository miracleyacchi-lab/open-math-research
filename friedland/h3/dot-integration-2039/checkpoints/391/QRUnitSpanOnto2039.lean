import FBAugmentMatrix

/- Actual coordinate combinations imply a genuine onto matrix. This
   is useful for the same-unmarked cross-column source witnesses:
   target bottom lifts and target support sums may require combining
   actual columns, not literal unit columns. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K D P:Type*} [Field K] [Fintype D] [Fintype P] [DecidableEq D]

theorem qrOntoOfUnitRange2039 (M:Matrix D P K)
    (units:∀d:D,Pi.single d (1:K)∈LinearMap.range M.mulVecLin):
    Function.Surjective M.mulVec := by
  classical
  intro y
  choose v hv using units
  refine ⟨∑ d:D,y d • v d,?_⟩
  change M.mulVecLin (∑ d:D,y d • v d)=y
  rw [map_sum]
  simp_rw [map_smul,hv]
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro d _ ne
    simp [ne]
  · simp

/-- Every actual coefficient vector column lies in the range; arbitrary
    signed sums of these are real column combinations, never an
    additional independent physical motion. -/
theorem qrActualColumnRange2039 [DecidableEq P] (M:Matrix D P K) (p:P):
    (fun d=>M d p)∈LinearMap.range M.mulVecLin := by
  refine ⟨Pi.single p 1,?_⟩
  change M.mulVec (Pi.single p 1)=_
  simp

#print axioms qrOntoOfUnitRange2039
#print axioms qrActualColumnRange2039
end RectangularH3.FBOriginalV24
