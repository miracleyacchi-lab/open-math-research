import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Abel

namespace RectangularH3.SharedSpine
open LinearMap Submodule Module
variable {V Y D : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup D] [Module ℂ D]

/-- The new private row of SHARED_SPINE §1, with the same second
component P as row 1. Its genuine eigenvector radials span exactly the
kernel increment, not just an independent subspace of that kernel. -/
theorem shared_row_eigen_radials {I : Type*}
    (old : V →ₗ[ℂ] Y × D) (e₀ e₁ : Y →ₗ[ℂ] V)
    (A₁ A : Y →ₗ[ℂ] Y) (P : Y →ₗ[ℂ] D)
    (h₀ : ∀ y, old (e₀ y) = (y, 0))
    (h₁ : ∀ y, old (e₁ y) = (A₁ y, P y))
    (b : Basis I ℂ Y) (μ : I → ℂ)
    (hb : ∀ i, (A - A₁) (b i) = μ i • b i) :
    LinearMap.ker (old.coprod (A.prod P)) =
      (LinearMap.ker old).map (LinearMap.inl ℂ V Y) ⊔
      Submodule.span ℂ (Set.range fun i => (-e₁ (b i) - μ i • e₀ (b i), b i)) := by
  let f : Y →ₗ[ℂ] V := e₁ + e₀.comp (A - A₁)
  let g : Y →ₗ[ℂ] V × Y := (-f).prod LinearMap.id
  have hf (y : Y) : old (f y) = (A y, P y) := by
    simp only [f, LinearMap.add_apply, LinearMap.comp_apply, map_add, h₁, h₀,
      Prod.mk_add_mk, LinearMap.sub_apply, add_zero]
    congr 1
    abel
  have hg : LinearMap.range g =
      Submodule.span ℂ (Set.range fun i => (-e₁ (b i) - μ i • e₀ (b i), b i)) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext i
    change (-(e₁ (b i) + e₀ ((A - A₁) (b i))), b i) = _
    rw [hb, map_smul]
    congr 1
    abel
  rw [← hg]
  ext p
  rcases p with ⟨x,y⟩
  constructor
  · intro hm
    have hx : old x + (A y, P y) = 0 := hm
    refine Submodule.mem_sup.mpr
      ⟨(x + f y, 0), ⟨x + f y, ?_, rfl⟩, g y, ⟨y,rfl⟩, ?_⟩
    · change old (x + f y) = 0
      rw [map_add, hf]
      exact hx
    · change (x + f y, 0) + (-f y, y) = (x,y)
      simp
  · intro hm
    obtain ⟨u, ⟨x,hx,rfl⟩, _, ⟨y,rfl⟩, hxy⟩ := Submodule.mem_sup.mp hm
    have heu : (LinearMap.inl ℂ V Y) x + g y = (x + -f y, y) := by
      change (x, (0 : Y)) + (-f y, y) = _
      rw [Prod.mk_add_mk, zero_add]
    rw [← hxy, heu]
    change old (x + -f y) + (A y, P y) = 0
    change old x = 0 at hx
    rw [map_add, map_neg, hx, zero_add, hf, neg_add_cancel]

#print axioms shared_row_eigen_radials
end RectangularH3.SharedSpine
