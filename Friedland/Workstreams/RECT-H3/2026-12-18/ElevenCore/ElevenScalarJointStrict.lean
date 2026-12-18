import ElevenScalarIncidenceStrict

namespace RectangularH3.ElevenCore

theorem scalar_joint_strict
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (q : U)
    (a : Fin 13 → (Fin 9 × Fin 6) → U → ℂ)
    (x : Fin 35 → Fin 9 → U → ℂ)
    (y : Fin 35 → Fin 6 → U → ℂ)
    (A : Fin 13 → (Fin 9 × Fin 6) → U →L[ℂ] ℂ)
    (X : Fin 35 → Fin 9 → U →L[ℂ] ℂ)
    (Y : Fin 35 → Fin 6 → U →L[ℂ] ℂ)
    (ha : ∀ k p, HasStrictFDerivAt (a k p) (A k p) q)
    (hx : ∀ j i, HasStrictFDerivAt (x j i) (X j i) q)
    (hy : ∀ j i, HasStrictFDerivAt (y j i) (Y j i) q) :
    HasStrictFDerivAt
      (fun w => fun j : Fin 35 => fun k : Fin 13 =>
        ∑ p : Fin 9 × Fin 6, a k p w * x j p.1 w * y j p.2 w)
      (ContinuousLinearMap.pi fun j : Fin 35 =>
        ContinuousLinearMap.pi fun k : Fin 13 =>
          ∑ p : Fin 9 × Fin 6,
            (a k p q * x j p.1 q) • Y j p.2 +
            y j p.2 q • (a k p q • X j p.1 + x j p.1 q • A k p)) q := by
  apply HasStrictFDerivAt.pi
  intro j
  apply HasStrictFDerivAt.pi
  intro k
  exact scalar_incidence_coordinate_strict q (a k) (x j) (y j)
    (A k) (X j) (Y j) (ha k) (hx j) (hy j)

end RectangularH3.ElevenCore
