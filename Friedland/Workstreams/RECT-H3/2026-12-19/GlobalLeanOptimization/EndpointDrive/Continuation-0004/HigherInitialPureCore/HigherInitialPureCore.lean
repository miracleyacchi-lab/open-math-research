import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
namespace RectangularH3.LowDeficit

theorem higher_initial_pure_kernel_iff
    {K I Y D : Type*} {V : I → Type*} [Field K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (F : ∀ i, Y ≃ₗ[K] V i) (H : ∀ i, Y →ₗ[K] V i) (P : Y →ₗ[K] D)
    (hAgree : ∀ v, P v = 0 → ∀ i, H i v = F i v)
    (ys : I → Y) (v : Y) :
    ((∀ i, F i (ys i) + H i v = 0) ∧ P v = 0) ↔
      (P v = 0 ∧ ∀ i, ys i = -v) := by
  constructor
  · rintro ⟨h, hv⟩
    refine ⟨hv, fun i => (F i).injective ?_⟩
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left (by simpa only [hAgree v hv i] using h i)
  · rintro ⟨hv,h⟩
    exact ⟨fun i => by rw [h i,map_neg,hAgree v hv i,neg_add_cancel],hv⟩

theorem higher_initial_core_surjective
    {K I Y D : Type*} {V : I → Type*} [Field K]
    [AddCommGroup Y] [Module K Y] [AddCommGroup D] [Module K D]
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (F : ∀ i, Y ≃ₗ[K] V i) (H : ∀ i, Y →ₗ[K] V i) (P : Y →ₗ[K] D)
    (hP : Function.Surjective P) :
    Function.Surjective (fun pair : (I → Y) × Y =>
      ((fun i => F i (pair.1 i) + H i pair.2), P pair.2)) := by
  rintro ⟨w,d⟩
  obtain ⟨v,hv⟩ := hP d
  refine ⟨(fun i => (F i).symm (w i - H i v),v), ?_⟩
  apply Prod.ext
  · funext i
    change F i ((F i).symm (w i - H i v)) + H i v = w i
    rw [(F i).apply_symm_apply,sub_add_cancel]
  · exact hv

#print axioms higher_initial_pure_kernel_iff
#print axioms higher_initial_core_surjective
end RectangularH3.LowDeficit
