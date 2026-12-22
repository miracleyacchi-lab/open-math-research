import ThirdG9LiteralPairDual0945
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.ThirdG9
open Matrix

noncomputable section

/-- The two literal slice-zero conclusions imply surjectivity of the
same augmented pair block. Since every row belongs to P or Q, there is
no remaining complementary slice. -/
theorem g9_odd_pair_physical_range1300 {a b c : ℕ} {P Q : Fin c}
    {U : Type*} [Fintype U]
    (M : Matrix (G9PairRow0945 a b c P Q) U ℂ)
    (hP : ∀ w, Mᵀ.mulVec w=0 → ∀ i j, w ⟨(i,j,P),by simp⟩=0)
    (hQ : ∀ w, Mᵀ.mulVec w=0 → ∀ i j, w ⟨(i,j,Q),by simp⟩=0) :
    Function.Surjective M.mulVec := by
  classical
  have hzero (w : G9PairRow0945 a b c P Q → ℂ) (h : Mᵀ.mulVec w=0) : w=0 := by
    funext q
    rcases q with ⟨⟨i,j,k⟩,hk⟩
    have he : k=P ∨ k=Q := by simpa using hk
    rcases he with rfl|rfl
    · exact hP w h i j
    · exact hQ w h i j
  have hi : Function.Injective Mᵀ.mulVecLin := by
    rw [←LinearMap.ker_eq_bot]
    ext w
    simp only [LinearMap.mem_ker,Submodule.mem_bot]
    exact ⟨hzero w,fun h => by rw [h,map_zero]⟩
  suffices h : LinearMap.range M.mulVecLin = ⊤ by
    exact LinearMap.range_eq_top.mp h
  apply Submodule.eq_top_of_finrank_eq
  change M.rank = _
  rw [←Matrix.rank_transpose,Matrix.rank,LinearMap.finrank_range_of_inj hi]
  
end
end RectangularH3.ThirdG9
