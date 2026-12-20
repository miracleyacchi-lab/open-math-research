import SixOneCommonFirstPivot
import SixOneOnesJointSpecialization

namespace RectangularH3.FirstAxes.SixOne
open Matrix
open scoped BigOperators Matrix
noncomputable section

theorem odd_full_pivot_specialization {n k l : ℕ}
    (e : Fin (n+1) ≃ (Fin k ⊕ Fin l) ⊕ Unit) :
    ∃ H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ, ∀ j,
      Function.Surjective (commonFirstDeleted H j).mulVec ∧
      ∀ x, (commonFirstDeleted H j).mulVec x = 0 → x=0 := by
  let H := LinearMap.toMatrix' (literalOddRemainder e)
  have hH (x : Fin (n+1) → ℂ) : H.mulVec x = literalOddRemainder e x :=
    LinearMap.toMatrix'_mulVec _ _
  refine ⟨H,fun j => ⟨?_,?_⟩⟩
  · apply commonFirst_deleted_surj
    intro u
    obtain ⟨x,hx,hu⟩ := literalOddRemainder_onto_zero_sum e u
    exact ⟨x,hx,(hH x).trans hu⟩
  · intro x hx
    rw [commonFirstDeleted_mulVec,hH] at hx
    have h := literalOddRemainder_zero_kernel e _ (commonFirstRestore_sum j x) hx
    funext i
    simpa [commonFirstRestore] using congrFun h (j.succAbove i)

theorem even_full_pivot_specialization {n k l : ℕ}
    (e : Fin (n+1) ≃ (Fin k ⊕ Fin l) ⊕ Bool)
    (W : Fin (n+1) → ℂ) (hnz : W≠0) (hsum : ∑ i,W i=0) :
    ∃ H : Matrix (Fin k ⊕ Fin l) (Fin (n+1)) ℂ, ∀ j,
      Function.Surjective (commonFirstDeleted H j).mulVec ∧
      (∀ x, (commonFirstDeleted H j).mulVec x=0 ↔
        ∃ α : ℂ, x=α • (W ∘ j.succAbove)) ∧
      ∃ i : Fin n, ∃ w : Fin n → ℂ, w i=1 ∧
        (∀ x, (commonFirstDeleted H j).mulVec x=0 ↔ ∃ α : ℂ,x=α • w) := by
  obtain ⟨e',he'⟩ := literalEvenRemainder_placement e W hnz
  let H := LinearMap.toMatrix' (literalEvenRemainder e' W)
  have hH (x : Fin (n+1) → ℂ) : H.mulVec x = literalEvenRemainder e' W x :=
    LinearMap.toMatrix'_mulVec _ _
  refine ⟨H,fun j => ⟨?_,?_⟩⟩
  · apply commonFirst_deleted_surj
    intro u
    obtain ⟨x,hx,hu⟩ := literalEvenRemainder_onto_zero_sum e' W u
    exact ⟨x,hx,(hH x).trans hu⟩
  · have hk := commonFirst_deleted_kernel H W hsum (fun y hy => by
      rw [hH]
      exact literalEvenRemainder_zero_kernel e' W he' hsum y hy) j
    refine ⟨hk,?_⟩
    let w₀ := W ∘ j.succAbove
    have hw₀ : w₀≠0 := commonFirst_deleted_nonzero W hsum hnz j
    have ⟨i,hi⟩ : ∃ i,w₀ i≠0 := by
      by_contra! hz
      exact hw₀ (funext hz)
    refine ⟨i,(w₀ i)⁻¹ • w₀,by simp [Pi.smul_apply,smul_eq_mul,hi],?_⟩
    intro x
    rw [hk x]
    change (∃ α : ℂ,x=α • w₀) ↔ (∃ α : ℂ,x=α • ((w₀ i)⁻¹ • w₀))
    constructor
    · rintro ⟨α,rfl⟩
      refine ⟨α*w₀ i,?_⟩
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ hi,mul_one]
    · rintro ⟨α,rfl⟩
      exact ⟨α*(w₀ i)⁻¹,(smul_smul _ _ _).symm⟩

end
end RectangularH3.FirstAxes.SixOne
