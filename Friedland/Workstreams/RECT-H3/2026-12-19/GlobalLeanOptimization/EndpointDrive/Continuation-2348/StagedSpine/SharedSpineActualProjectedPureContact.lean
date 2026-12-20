import SharedSpineContactActualTwoMaxima
import SharedSpineActualProjectedPureRaw

open scoped TensorProduct
namespace RectangularH3.SharedSpine.Literal
open Matrix Module

/-- Actual differentiation starts from the native projected pure lift.
The unprojected third velocities are constructed from precisely the
radials of these same marks, and need not be supplied by the caller. -/
theorem contact_of_actual_projected_pure_lift
    {a b c r : ℕ} {p n q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (ρ : Fin r → Vel a b) (s : Fin r)
    (U : Submodule ℂ (Vel a b)) (hρ : ρ s ∈ U)
    (N0 : RawIndex a b c → ℂ)
    (er : p ⊕ n ≃ RawArm a b c r) (ec : p ⊕ q ≃ RawIndex a b c)
    (hPivot : ((originalNormalMatrix x y z).submatrix
      (fun i => er (.inl i)) (fun j => ec (.inl j))).det ≠ 0)
    (hN0 : originalNormalMatrix x y z *ᵥ N0 = 0)
    (hMax : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ),
      (originalNormalMatrix x' y' z').rank ≤ Fintype.card p)
    (hMaxNormal : ∀ (x' : Fin r → Fin a → ℂ) (y' : Fin r → Fin b → ℂ) (z' : Fin r → Fin c → ℂ)
      (N : RawIndex a b c → ℂ),
      (originalNormalMatrix x' y' z').rank = Fintype.card p →
      originalNormalMatrix x' y' z' *ᵥ N = 0 →
      finrank ℂ (LinearMap.range (rawNormal N)) ≤ finrank ℂ (LinearMap.range (rawNormal N0)))
    (e : Fin c → ℂ) (v : Pair a b)
    (he : e ∈ LinearMap.ker (rawNormal N0))
    (hv : ∀ F ∈ LinearMap.range (rawNormal N0), F v = 0)
    (hPure : (∑ i : Fin r, z i ⊗ₜ[ℂ] (radialSpan x y).mkQ
      (pairD (x i) (ρ i).1 (y i) (ρ i).2)) = e ⊗ₜ[ℂ] (radialSpan x y).mkQ v) :
    let r₀ : U := ⟨ρ s,hρ⟩
    (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N0))).flip r₀ = 0 ∧
      ∀ η : U, (U.subtype.dualMap.comp (rawThirdEval (x s) (y s) (rawNormal N0))).flip η = 0 →
        (rawNormal N0 (z s)) (pairD (ρ s).1 η.val.1 (ρ s).2 η.val.2) = 0 := by
  obtain ⟨w,hw⟩ := original_pure_lift_of_projected_tensor x (fun i => (ρ i).1)
    y (fun i => (ρ i).2) z e v hPure
  exact contact_of_actual_two_maxima x y z ρ w s U hρ N0 er ec hPivot hN0 hMax
    hMaxNormal e v he hv hw

#print axioms contact_of_actual_projected_pure_lift
end RectangularH3.SharedSpine.Literal
