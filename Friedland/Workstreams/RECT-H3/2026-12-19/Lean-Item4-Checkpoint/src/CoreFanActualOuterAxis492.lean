import CoreFanActualLabelContact490
import CoreFanActualCoefficientExchange482

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial

/-- The first tensor factor used in the native upper bound is the same
single-label coefficient plane used by the weighted lower bound. -/
theorem actual_outer_axis492 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ)
    (x : σ → ℂ) (i : Fin r) :
    let Z := actualCoefficient460 e f x ∅
    (outerPairPlane449 (literalMarkOf294 (x ∘ e)) Z i).map Z.subtype =
      actualCoefficient460 e f x {i} := by
  dsimp only
  let Z := actualCoefficient460 e f x ∅
  change ((ker (fixedPairMatrix364 (literalMarkOf294 (x ∘ e)) i).mulVecLin).comap
      Z.subtype).map Z.subtype = _
  rw [Submodule.map_comap_subtype,← actual_coefficient_insert482 e f x ∅ i]
  rfl

#print axioms actual_outer_axis492
end RectangularH3.FortyEight.SmallWide
