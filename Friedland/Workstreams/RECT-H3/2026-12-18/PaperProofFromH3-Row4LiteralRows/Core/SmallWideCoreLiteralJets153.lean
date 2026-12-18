import SmallWideCoreRealizedJets153
import SmallWideCoreFactorCurve153

namespace RectangularH3.FortyEight.SmallWide
open Matrix Polynomial Filter
open scoped Topology
noncomputable section
variable {I K : Type*} {r s w : ℕ}

def coreLiteralAt153 (e : Fin s ≃ I × K)
    (x u : Fin r → I → ℂ) (y v : Fin r → K → ℂ) (t : ℂ) : Matrix (Fin s) (Fin r) ℂ :=
  Matrix.of fun i l => (x l (e i).1 + t * u l (e i).1) * (y l (e i).2 + t * v l (e i).2)

/-- The exact quotient lifting theorem on the literal factor variables of
CORE_FANS, allowing all factor perturbations, including outside blocks. -/
theorem core_literal_exact_derivative153 (e : Fin s ≃ I × K)
    (x u : Fin r → I → ℂ) (y v : Fin r → K → ℂ)
    (J : Matrix (Fin r) (Fin s) ℂ) (F Q : Matrix (Fin w) (Fin s) ℂ)
    (hdim : r+w=s)
    (hJ : J * (Matrix.of fun i l => x l (e i).1 * y l (e i).2) = 1)
    (hF : F * (Matrix.of fun i l => x l (e i).1 * y l (e i).2) = 0)
    (hSurj : Function.Surjective F.mulVec)
    (hQ : Q * (Matrix.of fun i l => x l (e i).1 * y l (e i).2) +
      F * (Matrix.of fun i l => u l (e i).1 * y l (e i).2 + x l (e i).1 * v l (e i).2) = 0) :
    ∃ W : Matrix (Fin w) (Fin s) P153,
      atZero153 W = F ∧ (∀ i j, HasDerivAt (fun t => (at153 t W) i j) (Q i j) 0) ∧
      (∀ᶠ t : ℂ in 𝓝 0,
        LinearIndependent ℂ (coreLiteralAt153 e x u y v t)ᵀ.row ∧
        Function.Surjective (at153 t W).mulVec ∧
        LinearMap.ker (at153 t W).mulVecLin =
          Submodule.span ℂ (Set.range (coreLiteralAt153 e x u y v t)ᵀ.row)) := by
  let B := (radialCurve153 x u y v).submatrix e id
  have hB (t : ℂ) : at153 t B = coreLiteralAt153 e x u y v t := by
    ext i l
    exact radialCurve_eval153 x u y v t (e i) l
  have hB0 : atZero153 B = Matrix.of fun i l => x l (e i).1 * y l (e i).2 := by
    ext i l
    exact radialCurve_atZero153 x u y v (e i) l
  have hBd : jet153 B = Matrix.of fun i l => u l (e i).1 * y l (e i).2 + x l (e i).1 * v l (e i).2 := by
    ext i l
    exact radialCurve_jet153 x u y v (e i) l
  obtain ⟨W,hW,hD,hK⟩ := core_exact_derivative153 B J F Q hdim
    (by rwa [hB0]) (by rwa [hB0]) hSurj (by rwa [hB0,hBd])
  exact ⟨W,hW,hD,hK.mono fun t ht => by rw [hB] at ht; exact ht⟩

#print axioms core_literal_exact_derivative153
end
end RectangularH3.FortyEight.SmallWide
