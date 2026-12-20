import SharedSpineContactCancel

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap

/-- Variation of the one marked true tangent term, with the lift
coefficients (ρ,w) held fixed in the original chart. The three terms
are the derivative of dR(ρ)⊗z + R⊗w when the marked pair and marked
third factor move. -/
def pairedLiftDifferential {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (z w : Fin c → ℂ) (ρ η : Vel a b) (ζ : Fin c → ℂ) : ℂ :=
  (T ζ) (pairD x ρ.1 y ρ.2) +
  (T z) (pairD ρ.1 η.1 ρ.2 η.2) +
  (T w) (pairD x η.1 y η.2)

/-- LIFTS §Contact identity, membership of the lift component in J:
in the same chart, the tested variation of the third factor gives B;
the tested pair variation restricted to B gives the restricted radical.
hkill is the exact differentiated-normal identity, not a rank or
generic-position assumption on separately sampled contact spaces. -/
theorem lift_velocity_mem_contact_of_differential_zero {a b c : ℕ}
    (x : Fin a → ℂ) (y : Fin b → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (U : Submodule ℂ (Vel a b))
    (z w : Fin c → ℂ) (ρ : U)
    (hkill : ∀ (η : U) (ζ : Fin c → ℂ),
      pairedLiftDifferential x y T z w ρ.val η.val ζ = 0) :
    (U.subtype.dualMap.comp (rawThirdEval x y T)).flip ρ = 0 ∧
      ∀ η : U, (U.subtype.dualMap.comp (rawThirdEval x y T)).flip η = 0 →
        (T z) (pairD ρ.val.1 η.val.1 ρ.val.2 η.val.2) = 0 := by
  constructor
  · apply LinearMap.ext
    intro ζ
    change (T ζ) (pairD x ρ.val.1 y ρ.val.2) = 0
    have h₀ : pairD ρ.val.1 0 ρ.val.2 0 = 0 := by
      funext i j
      change (0:ℂ)*ρ.val.2 j + ρ.val.1 i*0=0
      simp
    have h₁ : pairD x 0 y 0 = 0 := by
      funext i j
      change (0:ℂ)*y j + x i*0=0
      simp
    have h := hkill 0 ζ
    change (T ζ) (pairD x ρ.val.1 y ρ.val.2) +
      (T z) (pairD ρ.val.1 0 ρ.val.2 0) + (T w) (pairD x 0 y 0) = 0 at h
    simpa only [h₀,h₁,map_zero,add_zero] using h
  · intro η hη
    have hh := DFunLike.congr_fun hη w
    change (T w) (pairD x η.val.1 y η.val.2) = 0 at hh
    have ht := hkill η 0
    unfold pairedLiftDifferential at ht
    simpa only [map_zero, LinearMap.zero_apply, zero_add, hh, add_zero] using ht

#print axioms lift_velocity_mem_contact_of_differential_zero
end RectangularH3.SharedSpine.Literal
