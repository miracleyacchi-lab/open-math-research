import FiveCorePhysicalCotangentEquations
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix LinearMap

/-- A left inverse of the exact radial parametrization, not a new
independence assertion. -/
theorem original_radial_left_inverse {a b r : ℕ}
    (R : Matrix (Fin a × Fin b) (Fin r) ℂ)
    (hR : Function.Injective R.mulVecLin) :
    ∃ L : Matrix (Fin r) (Fin a × Fin b) ℂ, L * R = 1 := by
  obtain ⟨L,hL⟩ := R.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hR)
  refine ⟨LinearMap.toMatrix' L,?_⟩
  rw [← LinearMap.toMatrix'_toLin' R, ← LinearMap.toMatrix'_comp, Matrix.toLin'_apply', hL,
    LinearMap.toMatrix'_id]

/-- Literal POLES §1 / FIVECORE §1 cotangent implication.
Every physical row cotangent annihilating the actual quotient-basis and
radial variations is zero once the four original coefficient families
have only the zero β. No generic open or local chart theorem is used in
this algebraic implication. -/
theorem original_differential_cotangent_zero {a b h r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (P : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (T : Fin a → Matrix (Fin b) (Fin h) ℂ)
    (selected : Fin a → Prop)
    (hExact : LinearMap.range (radialColumns x y).mulVecLin = LinearMap.ker P.mulVecLin)
    (hIndependent : Function.Injective (radialColumns x y).mulVecLin)
    (hOff : ∀ i, ¬selected i → T i = 0)
    (hOn : ∀ i, selected i → T i * rowMap P i = 0)
    (hBasis : ∀ S : Matrix (Fin h) (Fin h) ℂ,
      ∑ i, Matrix.trace (T i * rowMap (S*P) i) = 0)
    (hAnnihilate : ∀ u v (Pdot : Matrix (Fin h) (Fin a × Fin b) ℂ),
      Pdot * radialColumns x y + P * radialDiff x u y v = 0 →
        ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0)
    (hTests : ∀ β : Matrix (Fin r) (Fin h) ℂ,
      (∀ s i, β.row s ⬝ᵥ (P *ᵥ (fun j : Fin a × Fin b => (Pi.single i 1 : Fin a → ℂ) j.1*y s j.2)) = 0) →
      (∀ s j, β.row s ⬝ᵥ (P *ᵥ (fun i : Fin a × Fin b => x s i.1*(Pi.single j 1 : Fin b → ℂ) i.2)) = 0) →
      (∀ i, ¬selected i → ∀ j k, (∑ s, x s i*y s j*β s k)=0) →
      (∀ i, selected i → ∀ j l,
        (∑ s, x s i*y s j*(∑ k, β s k * P k (i,l)))=0) →
      β = 0) :
    T = 0 := by
  have hKer := quotient_basis_motion_forces_kernel P T hBasis
  obtain ⟨β,hβ⟩ := original_radial_cotangent_factor P (radialColumns x y) T hExact hKer
  obtain ⟨L,hL⟩ := original_radial_left_inverse (radialColumns x y) hIndependent
  have ⟨hSingX,hSingY⟩ := original_two_variable_singularity x y P T β L hL hβ hAnnihilate
  have ⟨hRowsOff,hRowsOn⟩ := original_selected_unselected_readback x y P T β selected hβ hOff hOn
  have hZ := hTests β hSingX hSingY hRowsOff hRowsOn
  rw [hZ,Matrix.mul_zero] at hβ
  funext i j k
  exact congrFun (congrFun hβ (i,j)) k

#print axioms original_differential_cotangent_zero
end RectangularH3.FiveCorePoles.Cotangent
