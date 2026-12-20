import FiveCorePhysicalPairCertificate

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix

/-- From the original literal annihilation equality, carry the exact
chosen tensor-column numbering and characteristic-zero evaluation to
the physical pair chart. No finite sums are recalculated. -/
theorem physical_radial_annihilate_of_literal
    {K L D : Type*} [CommRing K] [CommRing L] [Fintype D]
    (f : K →+* L)
    (x : Fin R → Fin a → K) (y : Fin R → Fin b → K)
    (A : Matrix (Fin R) D K) (F : Matrix (Fin H) D K)
    (q : Fin a × Fin b ≃ D)
    (hA : rawBlockRadials x y = A.submatrix id q)
    (h : A * Fᵀ = 0) :
    rawBlockRadials (fun ν i => f (x ν i)) (fun ν j => f (y ν j)) *
      ((F.submatrix id q).map f)ᵀ = 0 := by
  have hm : (rawBlockRadials x y).map f =
      rawBlockRadials (fun ν i => f (x ν i)) (fun ν j => f (y ν j)) := by
    apply Matrix.ext
    rintro i ⟨j,k⟩
    exact f.map_mul _ _
  have hsub : (rawBlockRadials x y) * (F.submatrix id q)ᵀ = 0 := by
    rw [hA]
    change A.submatrix id q * Fᵀ.submatrix q id = 0
    rw [Matrix.submatrix_mul_equiv,h, Matrix.submatrix_zero]
    rfl
  rw [← hm, ← Matrix.transpose_map, ← Matrix.map_mul, hsub, Matrix.map_zero]
  exact f.map_zero

#print axioms physical_radial_annihilate_of_literal
end RectangularH3.FiveCorePoles.Cotangent
