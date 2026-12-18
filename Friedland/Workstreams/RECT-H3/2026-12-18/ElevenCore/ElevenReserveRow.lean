import ElevenSlotDensity
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace RectangularH3.ElevenCore

open Module

theorem reserve_row_exists
    {J Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V]
    (v : J → Y) (hv : LinearIndependent ℂ v)
    (F : J → Y →ₗ[ℂ] V) (lam : ℂ) :
    ∃ G : Y →ₗ[ℂ] V, ∀ j, G (v j) = lam • F j (v j) := by
  classical
  let b := Basis.sumExtend hv
  let G := b.constr ℂ (Sum.elim (fun j => lam • F j (v j)) (fun _ => 0))
  refine ⟨G, ?_⟩
  intro j
  have hj : b (Sum.inl j) = v j := by simp [b]
  rw [← hj]
  simp [G]

theorem reserve_graph_kernel
    {Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V]
    (F G : Y →ₗ[ℂ] V) (v : Y) (lam : ℂ)
    (h : G v = lam • F v) :
    F (-lam • v) + G v = 0 := by
  rw [map_smul, h, neg_smul, neg_add_cancel]

/-- Extend the independent prescribed vectors to a basis and set the
unprescribed values to zero. -/
theorem reserve_row_with_complement
    {J Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V]
    (v : J → Y) (hv : LinearIndependent ℂ v) (w : J → V) :
    ∃ (I : Type _) (b : Module.Basis (J ⊕ I) ℂ Y) (G : Y →ₗ[ℂ] V),
      (∀ j, b (Sum.inl j) = v j) ∧
      (∀ j, G (v j) = w j) ∧
      (∀ i, G (b (Sum.inr i)) = 0) := by
  classical
  let b := Basis.sumExtend hv
  let G := b.constr ℂ (Sum.elim w (fun _ => 0))
  have hb : ∀ j, b (Sum.inl j) = v j := by
    intro j
    simp [b]
  refine ⟨_, b, G, hb, ?_, ?_⟩
  · intro j
    rw [← hb j]
    simp [G]
  · intro i
    simp [G]

end RectangularH3.ElevenCore
