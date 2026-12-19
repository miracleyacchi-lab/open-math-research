import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import G29Block01RankTransport

namespace RectangularH3.External.G29

abbrev Mod01 := ZMod 1009

theorem sharedPivot01_value :
    (407 : Mod01) * 9 - 603 * 188 = 280 := by
  decide +kernel

theorem sharedPivot01_nonzero :
    (407 : Mod01) * 9 - 603 * 188 ≠ 0 := by
  rw [sharedPivot01_value]
  decide +kernel

variable {U V M N : Type*}
  [AddCommGroup U] [Module Mod01 U] [AddCommGroup V] [Module Mod01 V]
  [AddCommGroup M] [Module Mod01 M] [AddCommGroup N] [Module Mod01 N]

/-- Checks the final two-coefficient step. The equalities must come from
evaluating the chosen *literal* shared rows on the verified local kernels. -/
theorem sharedPivot01_glue
    (B₀ : U →ₗ[Mod01] M) (B₁ : V →ₗ[Mod01] N)
    (f₀ g₀ : U →ₗ[Mod01] Mod01) (f₁ g₁ : V →ₗ[Mod01] Mod01)
    (q₀ : U) (q₁ : V)
    (h₀ : ∀ u, B₀ u = 0 → ∃ t : Mod01, u = t • q₀)
    (h₁ : ∀ v, B₁ v = 0 → ∃ t : Mod01, v = t • q₁)
    (hf₀ : f₀ q₀ = 407) (hg₀ : g₀ q₀ = 188)
    (hf₁ : f₁ q₁ = 603) (hg₁ : g₁ q₁ = 9) :
    Function.Injective (fun x : U × V =>
      (B₀ x.1, B₁ x.2, f₀ x.1 + f₁ x.2, g₀ x.1 + g₁ x.2)) := by
  let _ : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  have h : f₀ q₀ * g₁ q₁ - f₁ q₁ * g₀ q₀ ≠ 0 := by
    simpa only [hf₀,hg₀,hf₁,hg₁] using sharedPivot01_nonzero
  exact injective_of_two_corank_one_banks (K := Mod01) B₀ B₁ f₀ g₀ f₁ g₁ q₀ q₁ h₀ h₁ h

#print axioms sharedPivot01_glue
end RectangularH3.External.G29
