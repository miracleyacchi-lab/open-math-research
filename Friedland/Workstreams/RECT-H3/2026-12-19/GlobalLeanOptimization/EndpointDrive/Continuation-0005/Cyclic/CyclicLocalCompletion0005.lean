import CyclicLocalReceiver0005

namespace RectangularH3.G29OneTarget
open MvPolynomial Matrix
open scoped TensorProduct

abbrev CyclicCompletionLabel0005 := Fin 608 ⊕ CyclicTailLabel0005

variable {G : Type*} [DecidableEq G]
variable (A : ∀ i : Fin 25, Fin (M i.val) → G)
variable (center : Fin 25 → G → ℂ) (speed : ∀ i : Fin 25, Fin (M i.val) → ℂ)
variable (dest : Fin 25 → G → Fin 25)

/-- Candidate first arms include the original reserves and fillers. For a
given receiver they use the g-th native first-axis direction, independent
of its owner. No assembled first arm is an added mark. -/
noncomputable def cyclicCompletionRow0005 (g : Fin 25) :
    Matrix (Fin 47 × Fin 75) CyclicCompletionLabel0005 (MvPolynomial RawCyclic2342 ℂ) :=
  Matrix.fromCols
    (fun q p => MvPolynomial.X (yi2342 p q.1) * MvPolynomial.X (zi2342 p q.2))
    (cyclicTailRow0005 A center speed dest g)

noncomputable def cyclicProjectedCompletion0005 {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (g : Fin 25) (t : RawYZ2320 → ℂ)
    (P : (Fin 47 → ℂ) →ₗ[ℂ] U) (Q : (Fin 75 → ℂ) →ₗ[ℂ] W) :
    (CyclicCompletionLabel0005 → ℂ) →ₗ[ℂ] (U ⊗[ℂ] W) :=
  ((TensorProduct.map P Q).comp (physicalPairCoordinates2320 47 75).symm.toLinearMap).comp
    ((cyclicCompletionRow0005 A center speed dest g).map (eval (physicalSeed2342 t))).mulVecLin

theorem cyclic_completion_first_entry0005 (g : Fin 25) (t : RawYZ2320 → ℂ)
    (q : Fin 47 × Fin 75) (p : Fin 608) :
    eval (physicalSeed2342 t) (cyclicCompletionRow0005 A center speed dest g q (.inl p)) =
      t (rawYIndex2320 p q.1) * t (rawZIndex2320 p q.2) := by
  simp only [cyclicCompletionRow0005, Matrix.fromCols, Matrix.of_apply, Sum.elim_inl,
    map_mul, eval_X]
  rfl

#print axioms cyclic_completion_first_entry0005
end RectangularH3.G29OneTarget
