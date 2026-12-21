import CyclicCommonMatrix2342

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped TensorProduct

abbrev CyclicTailLabel0005 := Σ i : Fin 25, Fin (M i.val) × JIdx2320 i

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (dest : Fin 25 → G → Fin 25)

/-- The unprojected row, with actual receiver matching on the original
tail-label set. The mask is independent of the raw specialization. -/
noncomputable def cyclicTailRow0005 (g : Fin 25) :
    Matrix (Fin 47 × Fin 75) CyclicTailLabel0005 (MvPolynomial RawCyclic2342 ℂ) :=
  fun q j =>
    if dest j.1 (A j.1 j.2.1) = g then
      cyclicTailMatrix2342 A center speed (fun i k h => if dest i k = h then 1 else 0)
        j.1 j.2.1 j.2.2 (g,q)
    else 0

/-- Local target for receiver g. P and Q are the actual chosen quotient
charts (not raw polynomial variables), to be transported by their exact kernels. -/
noncomputable def cyclicProjectedTail0005 {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (g : Fin 25) (t : RawYZ2320 → ℂ)
    (P : (Fin 47 → ℂ) →ₗ[ℂ] U) (Q : (Fin 75 → ℂ) →ₗ[ℂ] W) :
    (CyclicTailLabel0005 → ℂ) →ₗ[ℂ] (U ⊗[ℂ] W) :=
  ((TensorProduct.map P Q).comp (physicalPairCoordinates2320 47 75).symm.toLinearMap).comp
    ((cyclicTailRow0005 A center speed dest g).map (eval (physicalSeed2342 t))).mulVecLin

#print axioms cyclicProjectedTail0005
end RectangularH3.G29OneTarget
