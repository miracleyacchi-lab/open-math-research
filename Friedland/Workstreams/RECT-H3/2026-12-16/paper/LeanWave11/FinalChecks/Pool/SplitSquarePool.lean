import SplitOneCommon
import SplitResidual

namespace RectangularH3.Contact
open Module
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def squareTrueCommon (n : ℕ) : squareGenuine K n →ₗ[K] (SquareAxis n → K) :=
  (squareCommonProjection n).comp
    ((squareActualMatrix n).mulVecLin.comp (squareGenuine K n).subtype)

theorem square_residual_to_common (n : ℕ) :
    (LinearMap.ker (squareTruePrivate (K := K) n)).map (squareTrueCommon n) =
      squareResidualSpace K n := by
  ext x
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact ⟨⟨y,hy⟩,hxy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y.val,y.property,hy⟩

/-- The checked one-waste square block, repeated over any nonempty
collection of owners with one common receiver and one free exterior
middle direction, fills all private slots plus that receiver. -/
theorem pool_square_owners {I : Type*} [Fintype I] (j : I) (n : ℕ)
    (Q : E →ₗ[K] (SquareAxis n → K)) (hQ : Function.Surjective Q) :
    ∃ e : E, Function.Surjective (fun p : (I → squareGenuine K n) × K =>
      ((fun i => squareTruePrivate n (p.1 i)),
        (∑ i, squareTrueCommon n (p.1 i)) + p.2 • Q e)) := by
  have hp : ∀ _ : I, Function.Surjective (squareTruePrivate (K := K) n) := by
    intro i y
    obtain ⟨u,hu,hy⟩ := (square_true_private_and_diagnostic_excluded (K := K) n).1 y
    exact ⟨⟨u,hu⟩,hy⟩
  exact pool_one_common (fun _ => squareTruePrivate n) (fun _ => squareTrueCommon n)
    hp j Q hQ (by rw [square_residual_to_common]; exact squareResidual_hyperplane n)

#print axioms pool_square_owners
end RectangularH3.Contact
