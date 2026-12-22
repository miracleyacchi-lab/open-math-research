import SharedSpineSchubertNormalAffineMatrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace RectangularH3.SharedSpine
open Matrix LinearMap
variable {K D B : Type} [Field K] [DecidableEq B]
variable {b₀ k f d : ℕ}

/-- Convert the selected unit dual coordinate change N to the unique
primal change M used to extend the actual scalar slots. The same N and H
from the common Q-point give the physical normal evaluation. -/
theorem fullNormalAffineFrame_primal_readback
    (hfd : f ≤ d) (batch : Fin k → B)
    (N : Matrix (ReserveY b₀ k) (ReserveY b₀ k) K) (hN : IsUnit N)
    (H : Fin k → Matrix (Fin b₀ ⊕ D) (Fin d) K)
    (L : Fin k → Matrix (Fin k) (Fin f) K) :
    ∃ M : (ReserveY b₀ k → K) ≃ₗ[K] (ReserveY b₀ k → K),
      (∀ w, Nᵀ *ᵥ M w = w) ∧
      (∀ (i : Fin k) (l : Fin f) (w : ReserveY b₀ k → K),
        (fun y => fullNormalAffineFrame b₀ k f d hfd batch N H L i (.inl y) l) ⬝ᵥ M w =
          (fun z : ReserveY b₀ k => z.elim
            (fun a => H i (.inl a) (Fin.castLE hfd l))
            (fun a => if batch i = batch a then 0 else L i a l)) ⬝ᵥ w) := by
  classical
  have hu : IsUnit Nᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det N).mp hN
  let U := Nᵀ.toLinearEquiv' (Matrix.invertibleOfIsUnitDet Nᵀ hu)
  have hU (w : ReserveY b₀ k → K) : Nᵀ *ᵥ U.symm w = w := U.apply_symm_apply w
  refine ⟨U.symm,hU,?_⟩
  intro i l w
  let c : ReserveY b₀ k → K := fun z => z.elim
    (fun a => H i (.inl a) (Fin.castLE hfd l))
    (fun a => if batch i = batch a then 0 else L i a l)
  change (N *ᵥ c) ⬝ᵥ U.symm w = c ⬝ᵥ w
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hU]

#print axioms fullNormalAffineFrame_primal_readback
end RectangularH3.SharedSpine
