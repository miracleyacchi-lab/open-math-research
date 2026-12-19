import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The dimension increment underlying MIXED_GROWTH (5).
The multiplication operators need not be invertible. -/
open Module
namespace RectangularH3.FortyEight
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]

/-- Rank of a newly adjoining image, counting even the kernel of f as old. -/
theorem rank_increment (W U : Submodule K A) (f : A →ₗ[K] A) :
    finrank K (U ⊔ W.map f : Submodule K A) +
    finrank K (W ⊓ U.comap f : Submodule K A) = finrank K U + finrank K W := by
  have h₁ := ((U.mkQ.comp f).domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, LinearMap.ker_comp,
    Submodule.ker_mkQ, ← W.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    Submodule.map_comp] at h₁
  have h₂ := (U.mkQ.domRestrict (W.map f)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    ← (W.map f).finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_comm] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq U (W.map f)
  omega

omit [FiniteDimensional K A] in
theorem singleton_left_map (x : A) (W : Submodule K A) :
    Submodule.span K {x} * W = W.map (LinearMap.mulLeft K x) := by
  ext y
  rw [Submodule.mem_span_singleton_mul, Submodule.mem_map]
  simp only [LinearMap.mulLeft_apply]

/-- For each column separately the same comparison subspace works. -/
theorem growth_step (D W U : Submodule K A) (x : A) :
    finrank K (D * (U ⊔ Submodule.span K {x} * W)) +
    finrank K (D * (W ⊓ U.comap (LinearMap.mulLeft K x))) ≤
    finrank K (D * U) + finrank K (D * W) := by
  have h : D * (W ⊓ U.comap (LinearMap.mulLeft K x)) ≤
      D * W ⊓ (D * U).comap (LinearMap.mulLeft K x) := by
    apply Submodule.mul_le.mpr
    intro d hd w hw
    refine ⟨Submodule.mul_mem_mul hd hw.1, ?_⟩
    change x * (d * w) ∈ D * U
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hd (show x * w ∈ U from hw.2)
  rw [Submodule.mul_sup, mul_left_comm D (Submodule.span K {x}), singleton_left_map]
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans_eq
    (rank_increment (D * W) (D * U) (LinearMap.mulLeft K x))

#print axioms rank_increment
#print axioms singleton_left_map
#print axioms growth_step
end RectangularH3.FortyEight
