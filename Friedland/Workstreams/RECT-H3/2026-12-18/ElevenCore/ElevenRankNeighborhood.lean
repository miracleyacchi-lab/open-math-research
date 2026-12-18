import ElevenPolynomialGraphFiber

namespace RectangularH3.ElevenCore

theorem finite_nonzero_neighborhood
    {U I : Type*} [TopologicalSpace U] [Fintype I]
    (p : I → U → ℂ) (x : U)
    (hc : ∀ i, ContinuousAt (p i) x)
    (hn : ∀ i, p i x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ i, p i y ≠ 0 := by
  classical
  apply Filter.eventually_all.mpr
  intro i
  have h : {z : ℂ | z ≠ 0} ∈ 𝓝 (p i x) :=
    isOpen_compl_singleton.mem_nhds (hn i)
  exact (hc i).eventually h

theorem finite_minor_neighborhood
    {U I : Type*} [TopologicalSpace U] [Fintype I]
    (n : I → ℕ)
    (P : ∀ i, U → Matrix (Fin (n i)) (Fin (n i)) ℂ)
    (x : U)
    (hc : ∀ i, ContinuousAt (fun y => (P i y).det) x)
    (hn : ∀ i, (P i x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ i, (P i y).det ≠ 0 :=
  finite_nonzero_neighborhood (fun i y => (P i y).det) x hc hn

/-- Restrict a local right inverse to any prescribed neighborhood of
the base point, in particular the common rank-preserving neighborhood. -/
theorem restrict_local_section
    {U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    (s : B → U) (x : U) (b : B) (G : Set U)
    (hs : ContinuousAt s b) (hx : s b = x)
    (hG : G ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 b, s z ∈ G := by
  have h : G ∈ 𝓝 (s b) := by rw [hx]; exact hG
  exact hs.eventually h

theorem rank_preserving_section
    {U B I : Type*} [TopologicalSpace U] [TopologicalSpace B] [Fintype I]
    (s : B → U) (x : U) (b : B)
    (p : I → U → ℂ)
    (hs : ContinuousAt s b) (hx : s b = x)
    (hc : ∀ i, ContinuousAt (p i) x)
    (hn : ∀ i, p i x ≠ 0) :
    ∀ᶠ z in 𝓝 b, ∀ i, p i (s z) ≠ 0 :=
  restrict_local_section s x b _ hs hx (finite_nonzero_neighborhood p x hc hn)

#print axioms rank_preserving_section

end RectangularH3.ElevenCore
