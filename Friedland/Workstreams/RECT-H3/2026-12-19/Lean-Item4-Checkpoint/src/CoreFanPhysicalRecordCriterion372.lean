import CoreFanPhysicalRecord323
import Mathlib.LinearAlgebra.Isomorphisms

/-! The selected-cross gauge lemma cannot replace whole-record dominance.
For the whole fixed domain the exact remaining task is the restriction
of true mark velocities to the seed record kernel. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section
variable {K D W U : Type*} [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup W] [Module K W]

private theorem physical_factor_zero_kernel372 (F Y : D →ₗ[K] W)
    (hY : ∀ x ∈ ker F, Y x = 0) :
    ∃ A : W →ₗ[K] W, A.comp F = Y := by
  let Yq := (ker F).liftQ Y (fun x hx => mem_ker.mpr (hY x hx))
  let Yr := Yq.comp F.quotKerEquivRange.symm.toLinearMap
  obtain ⟨A,hA⟩ := Yr.exists_extend
  refine ⟨A,?_⟩
  ext x
  have hx : F x ∈ range F := ⟨x,rfl⟩
  change A (F x) = Y x
  have h := LinearMap.congr_fun hA (⟨F x,hx⟩ : range F)
  change A (F x) = Yq (F.quotKerEquivRange.symm ⟨F x,hx⟩) at h
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at h
  exact h

/-- Every whole-domain jet is reached exactly when the genuine ungauged
variations fill the seed kernel block. An ambient target basis change
fills the complementary block, but does not fill the kernel block. -/
theorem physical_record_surj_iff_kernel372 (F : D →ₗ[K] W) (d : U → (D →ₗ[K] W)) :
    (∀ Y : D →ₗ[K] W, ∃ (A : W →ₗ[K] W) (u : U), A.comp F + d u = Y) ↔
    (∀ Y : (ker F) →ₗ[K] W, ∃ u : U, (d u).comp (ker F).subtype = Y) := by
  constructor
  · intro h Y
    obtain ⟨E,hE⟩ := Y.exists_extend
    obtain ⟨A,u,hu⟩ := h E
    refine ⟨u,?_⟩
    ext x
    have hx : F x = 0 := mem_ker.mp x.property
    have h := LinearMap.congr_fun hu (x : D)
    change A (F x) + d u x = E x at h
    simpa [hx,← LinearMap.congr_fun hE x] using h
  · intro h Y
    obtain ⟨u,hu⟩ := h (Y.comp (ker F).subtype)
    have hG : ∀ x ∈ ker F, (Y - d u) x = 0 := by
      intro x hx
      have h := LinearMap.congr_fun hu (⟨x,hx⟩ : ker F)
      exact sub_eq_zero.mpr h.symm
    obtain ⟨A,hA⟩ := physical_factor_zero_kernel372 F (Y-d u) hG
    exact ⟨A,u,by rw [hA,sub_add_cancel]⟩

#print axioms physical_record_surj_iff_kernel372
end
end RectangularH3.FortyEight.SmallWide
