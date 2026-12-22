import X2CotypeOwnerAssignment1444
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.X2
open Matrix LinearMap Submodule
variable {K B T Z A D U E H V₁ V₂ V₃ N : Type*} [Field K]
  [Fintype B] [Fintype T] [DecidableEq B] [DecidableEq T] [Fintype A]
  [Fintype V₁] [Fintype V₂] [Fintype V₃]
local notation "F" => (B ⊕ T)
local notation "Slot" => CotypeOwnerSlot1444 B T Z A D U E H V₁ V₂ V₃

/-- The evaluated cofactor frame lies in the actual original owner bank.
Both intersection coefficient banks must lie there before multiplying
by the common source adjugate. -/
theorem x2_cotype_owner_frame_range1858
    (t : Slot → K) (star : T) (e : F ≃ A ⊕ (D ⊕ U) ⊕ E)
    (Next : Matrix N V₁ K) (Out : Matrix N V₂ K) (Own : Matrix N V₃ K)
    (hN : LinearMap.range Next.mulVecLin ≤ LinearMap.range Own.mulVecLin)
    (hO : LinearMap.range Out.mulVecLin ≤ LinearMap.range Own.mulVecLin) :
    LinearMap.range (cotypeOwnerFrame1444 t star e Next Out Own).mulVecLin ≤
      LinearMap.range Own.mulVecLin := by
  let X : Matrix V₁ A K := fun i j => t (.nxtCoef i j)
  let Y : Matrix V₂ (D ⊕ U) K := fun i j => t (.outCoef i j)
  let Z : Matrix V₃ E K := fun i j => t (.ownCoef i j)
  let M := (cotypeTarget1419 Next Out Own X Y Z).submatrix _root_.id e
  have hM : LinearMap.range M.mulVecLin ≤ LinearMap.range Own.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases h : e i with (j|(j|j))
    · have hv : M.col i = Next.mulVec (X.col j) := by
        funext k
        change (cotypeTarget1419 Next Out Own X Y Z) k (e i) = _
        rw [h]
        rfl
      rw [hv]
      exact hN ⟨_,rfl⟩
    · have hv : M.col i = Out.mulVec (Y.col j) := by
        funext k
        change (cotypeTarget1419 Next Out Own X Y Z) k (e i) = _
        rw [h]
        rfl
      rw [hv]
      exact hO ⟨_,rfl⟩
    · have hv : M.col i = Own.mulVec (Z.col j) := by
        funext k
        change (cotypeTarget1419 Next Out Own X Y Z) k (e i) = _
        rw [h]
        rfl
      rw [hv]
      exact ⟨_,rfl⟩
  rintro _ ⟨v,rfl⟩
  change (M * (cotypeOwnerSource1444 t star e).adjugate).mulVec v ∈ _
  rw [← Matrix.mulVec_mulVec]
  exact hM ⟨_,rfl⟩

#print axioms x2_cotype_owner_frame_range1858
end RectangularH3.X2
