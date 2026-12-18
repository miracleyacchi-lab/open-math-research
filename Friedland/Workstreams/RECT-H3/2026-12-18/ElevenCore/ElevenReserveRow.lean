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

end RectangularH3.ElevenCore
