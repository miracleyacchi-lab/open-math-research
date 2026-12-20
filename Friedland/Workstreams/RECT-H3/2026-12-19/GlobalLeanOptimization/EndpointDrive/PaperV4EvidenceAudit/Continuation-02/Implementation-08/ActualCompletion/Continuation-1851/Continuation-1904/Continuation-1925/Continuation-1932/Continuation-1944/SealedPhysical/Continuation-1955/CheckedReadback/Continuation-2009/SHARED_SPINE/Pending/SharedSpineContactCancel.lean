import SharedSpineLiteralTangent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace RectangularH3.SharedSpine.Literal
open Module LinearMap
abbrev Vel (a b : ℕ) := (Fin a → ℂ) × (Fin b → ℂ)

def pairDLinear {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ) : Vel a b →ₗ[ℂ] Pair a b where
  toFun ρ := pairD x ρ.1 y ρ.2
  map_add' ρ σ := by
    funext i j
    change (ρ.1 i + σ.1 i)*y j + x i*(ρ.2 j + σ.2 j) =
      (ρ.1 i*y j + x i*ρ.2 j) + (σ.1 i*y j + x i*σ.2 j)
    ring
  map_smul' k ρ := by
    funext i j
    change (k*ρ.1 i)*y j + x i*(k*ρ.2 j) = k*(ρ.1 i*y j+x i*ρ.2 j)
    ring

def hessianForm {a b : ℕ} (F : Dual ℂ (Pair a b)) (ρ : Vel a b) : Dual ℂ (Vel a b) :=
  F.comp (pairDLinear ρ.1 ρ.2)

/-- The mixed coefficient in the original literal pair coordinates. -/
theorem mixed_radial_expansion {a b : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (ρ σ : Vel a b) (s t : ℂ) :
    radial (x+s • ρ.1+t • σ.1) (y+s • ρ.2+t • σ.2) =
      radial x y + s • pairD x ρ.1 y ρ.2 + t • pairD x σ.1 y σ.2 +
      (s*s) • radial ρ.1 ρ.2 + (t*t) • radial σ.1 σ.2 +
      (s*t) • pairD ρ.1 σ.1 ρ.2 σ.2 := by
  funext i j
  change (x i+s*ρ.1 i+t*σ.1 i)*(y j+s*ρ.2 j+t*σ.2 j) =
    x i*y j + s*(ρ.1 i*y j+x i*ρ.2 j) + t*(σ.1 i*y j+x i*σ.2 j) +
    (s*s)*(ρ.1 i*ρ.2 j)+(t*t)*(σ.1 i*σ.2 j)+(s*t)*(σ.1 i*ρ.2 j+ρ.1 i*σ.2 j)
  ring

def rawThirdEval {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b)) :
    (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Vel a b) := (pairDLinear x y).dualMap.comp T

/-- Exact algebraic content of the cancellation step in PROOF.md:
vanishing of the mixed coefficient on B produces a velocity of the actual
third axis, through T, not an arbitrary covector on the pair tangent. -/
theorem rawThird_cancel_iff {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (U : Submodule ℂ (Vel a b)) (q : Dual ℂ U) :
    let D := (U.subtype.dualMap.comp (rawThirdEval x y T)).flip
    (∀ v : U, D v = 0 → q v = 0) ↔
    ∃ w : Fin c → ℂ, ∀ v : U, (T w) (pairD x v.val.1 y v.val.2) + q v = 0 := by
  dsimp only
  let A := U.subtype.dualMap.comp (rawThirdEval x y T)
  let D := A.flip
  change (∀ v : U, D v = 0 → q v = 0) ↔ _
  constructor
  · intro h
    have hq : -q ∈ (LinearMap.ker D).dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _ _).2
      intro v hv
      have H := h v (LinearMap.mem_ker.1 hv)
      change -(q v) = 0
      rw [H, neg_zero]
    rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hq
    obtain ⟨w,hw⟩ := hq
    refine ⟨w,?_⟩
    intro v
    have H := DFunLike.congr_fun hw v
    change (T w) (pairD x v.val.1 y v.val.2) = -(q v) at H
    rw [H, neg_add_cancel]
  · rintro ⟨w,hw⟩ v hv
    have H := DFunLike.congr_fun hv w
    change (T w) (pairD x v.val.1 y v.val.2) = 0 at H
    simpa only [H, zero_add] using hw v

/-- One-label tangent with literal mixed Hessian and any prescribed
first-order form motion q₀, after the same restricted-covector test. -/
theorem rawThird_cancel_hessian {a b c : ℕ} (x : Fin a → ℂ) (y : Fin b → ℂ)
    (T : (Fin c → ℂ) →ₗ[ℂ] Dual ℂ (Pair a b))
    (U : Submodule ℂ (Vel a b)) (F q₀ : Dual ℂ (Pair a b)) (η : U)
    (h : ∀ v : U,
      (U.subtype.dualMap.comp (rawThirdEval x y T)).flip v = 0 →
      q₀ (pairD x v.val.1 y v.val.2) + F (pairD η.val.1 v.val.1 η.val.2 v.val.2) = 0) :
    ∃ w : Fin c → ℂ, ∀ v : U,
      (T w) (pairD x v.val.1 y v.val.2) +
        (q₀ (pairD x v.val.1 y v.val.2) +
          F (pairD η.val.1 v.val.1 η.val.2 v.val.2)) = 0 :=
  (rawThird_cancel_iff x y T U
    ((q₀.comp (pairDLinear x y) + hessianForm F η.val).comp U.subtype)).1 h

#print axioms mixed_radial_expansion
#print axioms rawThird_cancel_iff
#print axioms rawThird_cancel_hessian
end RectangularH3.SharedSpine.Literal
