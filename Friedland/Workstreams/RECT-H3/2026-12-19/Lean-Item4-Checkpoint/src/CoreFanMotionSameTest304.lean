import CoreFanMotionBorderMatrix302

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K U V R S : Type*} [Field K] [Fintype V] [Fintype U]
  [Fintype R] [Fintype S]

private theorem transpose_range_test304 {J : Type*} [Fintype J]
    (W : Matrix V J K) (x : V → K) :
    W.transpose *ᵥ x=0 ↔ ∀ v ∈ LinearMap.range W.mulVecLin, x ⬝ᵥ v=0 := by
  have hTr : x ᵥ* W=W.transpose *ᵥ x := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose W.transpose x
  constructor
  · intro h _ hv
    obtain ⟨u,rfl⟩ := hv
    change x ⬝ᵥ (W *ᵥ u)=0
    rw [dotProduct_mulVec,hTr,h,zero_dotProduct]
  · intro h
    classical
    funext j
    have hj := h _ (LinearMap.mem_range_self W.mulVecLin (Pi.single j (1:K)))
    change x ⬝ᵥ (W *ᵥ Pi.single j 1)=0 at hj
    rw [dotProduct_mulVec,hTr,dotProduct_single_one] at hj
    exact hj

/-- Basis-independent equality of literal test kernels. -/
theorem same_word_test_kernel304 (W : Matrix V R K) (G : Matrix V S K)
    (X : Matrix V U K) (h : LinearMap.range W.mulVecLin=LinearMap.range G.mulVecLin) :
    LinearMap.ker (W.transpose*X).mulVecLin = LinearMap.ker (G.transpose*X).mulVecLin := by
  ext u
  change (W.transpose * X) *ᵥ u=0 ↔ (G.transpose * X) *ᵥ u=0
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec, transpose_range_test304,
    transpose_range_test304,h]

#print axioms same_word_test_kernel304
end
end RectangularH3.Projective.MotionLift
