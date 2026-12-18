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

/-- Use the same extended basis for the spare row and its graph correction. -/
theorem reserve_graph_section
    {J Y V : Type*} [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup V] [Module ℂ V]
    (v : J → Y) (hv : LinearIndependent ℂ v)
    (F : Fin 8 → Y →ₗ[ℂ] V) (a : J → Fin 8) (c : ℂ) :
    ∃ (I : Type _) (b : Module.Basis (J ⊕ I) ℂ Y)
      (G : Y →ₗ[ℂ] V) (S : Y →ₗ[ℂ] (Fin 8 → Y)),
      (∀ j, b (Sum.inl j) = v j) ∧
      (∀ j, G (v j) = c • F (a j) (v j)) ∧
      (∀ i, G (b (Sum.inr i)) = 0) ∧
      (∀ j, S (v j) = Pi.single (a j) (-c • v j)) ∧
      (∀ i, S (b (Sum.inr i)) = 0) ∧
      (∀ y, (∑ t : Fin 8, F t (S y t)) + G y = 0) := by
  classical
  obtain ⟨I,b,G,hb,hG,hG0⟩ :=
    reserve_row_with_complement v hv (fun j => c • F (a j) (v j))
  let S := b.constr ℂ (Sum.elim (fun j => Pi.single (a j) (-c • v j)) (fun _ => 0))
  have hS : ∀ j, S (v j) = Pi.single (a j) (-c • v j) := by
    intro j
    rw [← hb j]
    simp [S]
  have hS0 : ∀ i, S (b (Sum.inr i)) = 0 := by
    intro i
    simp [S]
  let L : Y →ₗ[ℂ] V := (∑ t : Fin 8, (F t).comp ((LinearMap.proj t).comp S)) + G
  have hL : L = 0 := by
    apply b.ext
    intro i
    change (∑ t : Fin 8, F t (S (b i) t)) + G (b i) = 0
    cases i with
    | inl j =>
      rw [hb j, hS j, hG j]
      simp [Pi.single_apply, map_smul, neg_smul]
    | inr j =>
      rw [hS0 j, hG0 j]
      simp
  refine ⟨I,b,G,S,hb,hG,hG0,hS,hS0,?_⟩
  intro y
  have he := LinearMap.congr_fun hL y
  simpa [L, LinearMap.sum_apply, LinearMap.comp_apply] using he

end RectangularH3.ElevenCore
