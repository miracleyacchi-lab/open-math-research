import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Prod

namespace RectangularH3.External.G29

variable {K U V M N : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The injectivity step for the transpose of Block01. The two ordinary
row banks are independent inputs; the chosen two shared rows couple their
one-dimensional kernels. No certificate computation is assumed verified
by this theorem. -/
theorem injective_of_two_corank_one_banks
    (B₀ : U →ₗ[K] M) (B₁ : V →ₗ[K] N)
    (f₀ g₀ : U →ₗ[K] K) (f₁ g₁ : V →ₗ[K] K)
    (q₀ : U) (q₁ : V)
    (h₀ : ∀ u, B₀ u = 0 → ∃ t : K, u = t • q₀)
    (h₁ : ∀ v, B₁ v = 0 → ∃ t : K, v = t • q₁)
    (hdet : f₀ q₀ * g₁ q₁ - f₁ q₁ * g₀ q₀ ≠ 0) :
    Function.Injective (fun x : U × V =>
      (B₀ x.1, B₁ x.2, f₀ x.1 + f₁ x.2, g₀ x.1 + g₁ x.2)) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  have hB₀ : B₀ u = B₀ u' := congrArg Prod.fst h
  have hB₁ : B₁ v = B₁ v' := congrArg (fun z => z.2.1) h
  have hf : f₀ u + f₁ v = f₀ u' + f₁ v' := congrArg (fun z => z.2.2.1) h
  have hg : g₀ u + g₁ v = g₀ u' + g₁ v' := congrArg (fun z => z.2.2.2) h
  obtain ⟨s,hs⟩ := h₀ (u-u') (by simp [map_sub,hB₀])
  obtain ⟨t,ht⟩ := h₁ (v-v') (by simp [map_sub,hB₁])
  have hf' : s * f₀ q₀ + t * f₁ q₁ = 0 := by
    have k : f₀ (u-u') + f₁ (v-v') = 0 := by
      rw [map_sub,map_sub,sub_add_sub_comm,hf,sub_self]
    simpa [hs,ht] using k
  have hg' : s * g₀ q₀ + t * g₁ q₁ = 0 := by
    have k : g₀ (u-u') + g₁ (v-v') = 0 := by
      rw [map_sub,map_sub,sub_add_sub_comm,hg,sub_self]
    simpa [hs,ht] using k
  have ss : s = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hdet
    calc
      s * (f₀ q₀ * g₁ q₁ - f₁ q₁ * g₀ q₀) =
        (s*f₀ q₀+t*f₁ q₁)*g₁ q₁ - (s*g₀ q₀+t*g₁ q₁)*f₁ q₁ := by ring
      _ = 0 := by rw [hf',hg']; simp
  have ts : t = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right hdet
    calc
      t * (f₀ q₀ * g₁ q₁ - f₁ q₁ * g₀ q₀) =
        (s*g₀ q₀+t*g₁ q₁)*f₀ q₀ - (s*f₀ q₀+t*f₁ q₁)*g₀ q₀ := by ring
      _ = 0 := by rw [hf',hg']; simp
  exact Prod.ext (sub_eq_zero.mp (by simpa [ss] using hs))
    (sub_eq_zero.mp (by simpa [ts] using ht))

#print axioms injective_of_two_corank_one_banks
end RectangularH3.External.G29
