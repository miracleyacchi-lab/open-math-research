import ExactVelocity
import Mathlib.LinearAlgebra.Span.Basic

namespace RectangularH3.OneSided
open scoped BigOperators

variable {K A B C I : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- The planar pivot eliminates the entire B×span(Z) rectangle even
if the individual labels in the middle or third space are not bases. -/
theorem plane_pivot_span (F : Probes K A B C)
    {u v : A} {s : I → K} (hs : Function.Injective s)
    {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u+s i • v) y z)
    (hy : Submodule.span K (Set.range y) = ⊤) :
    ∀ b c, c ∈ Submodule.span K (Set.range z) →
      F v b c = 0 ∧ F u b c = 0 := by
  have aux (a : A) (ha : ∀ i j, F a (y j) (z i) = 0) (b : B) (c : C)
      (hc : c ∈ Submodule.span K (Set.range z)) : F a b c = 0 := by
    have hj (i : I) : F a b (z i) = 0 := by
      have hp : b ∈ Submodule.span K (Set.range y) := by
        rw [hy]; exact Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨j,rfl⟩; exact ha i j
      · simp
      · intro x y _ _ hx hy
        simp [hx,hy]
      · intro r x _ hx
        simp [hx]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨i,rfl⟩; exact hj i
    · simp
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro r x _ hx
      simp [hx]
  intro b c hc
  exact ⟨aux v (fun i j => (plane_pivot F hs h i j).1) b c hc,
    aux u (fun i j => (plane_pivot F hs h i j).2) b c hc⟩

/-- After killing the transverse G contraction, the original ordinary
arms are the exact pure-H arms; no limiting passage is used. -/
theorem erase_voice (F : Probes K A B C)
    {u v g : A} {s w : I → K} {y : I → B} {z : I → C}
    (h : Annihilates F (fun i => u+s i • v+w i • g) y z)
    (hg : ∀ b c, F g b c = 0) :
    Annihilates F (fun i => u+s i • v) y z := by
  refine ⟨h.armA,?_,?_⟩
  · intro i b
    simpa [hg] using h.armB i b
  · intro i c
    simpa [hg] using h.armC i c

#print axioms plane_pivot_span
#print axioms erase_voice
end RectangularH3.OneSided
