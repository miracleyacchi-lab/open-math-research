import ProjectedTangent
import ContactOpen

namespace RectangularH3.G29OneTarget

open Matrix MvPolynomial

/-- Consume the actual cleared cyclic column family. In particular a rank
witness at zero need not itself be a legal tangent specialization. -/
theorem cyclic_grid_of_cleared_columns2258 {a b c r : ℕ} {σ J : Type*} [Fintype J]
    (M : Matrix (TensorIndex a b c) J (MvPolynomial σ ℂ))
    (guard : MvPolynomial σ ℂ) (hguard : guard ≠ 0)
    (x : (σ → ℂ) → Fin r → Fin a → ℂ)
    (y : (σ → ℂ) → Fin r → Fin b → ℂ)
    (z : (σ → ℂ) → Fin r → Fin c → ℂ)
    (seed : σ → ℂ) (hrank : Function.Surjective (M.map (eval seed)).mulVec)
    (hcol : ∀ t : σ → ℂ, eval t guard ≠ 0 → ∀ j : J,
      (fun p => eval t (M p j)) ∈ LinearMap.range (tangentMatrix (x t) (y t) (z t)).mulVecLin) :
    GridSpan a b c r := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have hg : Contact.Generic (fun t : σ → ℂ => eval t guard ≠ 0) :=
    ⟨guard,hguard,fun _ h => h⟩
  obtain ⟨t,ht,hM⟩ := (hg.and (Contact.generic_surjective M ⟨seed,hrank⟩)).nonempty
  apply grid_of_complex (complexSpan_of_tangent_matrix (x t) (y t) (z t) ?_)
  intro T
  obtain ⟨u,hu⟩ := hM T
  let S := LinearMap.range (tangentMatrix (x t) (y t) (z t)).mulVecLin
  suffices T ∈ S by exact this
  have hs := S.sum_mem (fun j (_ : j ∈ (Finset.univ : Finset J)) =>
    S.smul_mem (u j) (hcol t ht j))
  rw [← hu]
  convert hs using 1
  ext p
  simp [Matrix.mulVec, dotProduct, mul_comm]

#print axioms cyclic_grid_of_cleared_columns2258

end RectangularH3.G29OneTarget
