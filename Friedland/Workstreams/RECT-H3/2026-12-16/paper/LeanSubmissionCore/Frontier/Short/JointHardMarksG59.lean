import IndependenceHardG59
import ReservedDualG59
namespace RectangularH3.G59
noncomputable section
variable {ι : Type*} [DecidableEq ι] {b : ℕ}

theorem erase_notMem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (y : ι → W) (s : Finset ι) (j : ι) (h : j ∈ s)
    (hi : LinearIndependent ℂ (fun t : s => y t.val)) :
    y j ∉ Submodule.span ℂ (y '' ((s.erase j : Finset ι) : Set ι)) := by
  change LinearIndepOn ℂ y (s : Set ι) at hi
  simpa using hi.notMem_span h

theorem insert_notMem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (y : ι → W) (s : Finset ι) (j : ι) (h : j ∉ s)
    (hi : LinearIndependent ℂ (fun t : ↥(insert j s) => y t.val)) :
    y j ∉ Submodule.span ℂ (y '' (s : Set ι)) := by
  change LinearIndepOn ℂ y ((insert j s : Finset ι) : Set ι) at hi
  rw [Finset.coe_insert] at hi
  exact hi.notMem_span_of_insert h

/-- Simultaneous hard-case old B marks: each reserved donor sees a
direction shared with its recipient with normalized donor coordinate;
the reserved vector itself is outside the recipient span. All three
tests are on one common old-factor list, as required by G59. -/
theorem hard_old_marks {J : Type*} [Fintype J]
    (D R : J → Finset ι) (j₀ : J → ι)
    (hj : ∀ j, j₀ j ∈ D j) (hn : ∀ j, j₀ j ∉ R j)
    (hd : ∀ j, (D j).card ≤ b)
    (hr : ∀ j, (insert (j₀ j) (R j)).card ≤ b)
    (h : ∀ j, b ≤ ((D j).erase (j₀ j) ∪ R j).card) :
    Contact.Generic (fun p : ι × Fin b → ℂ => ∀ j,
      let y := fun t k => p (t,k)
      (y (j₀ j) ∉ Submodule.span ℂ (y '' (R j : Set ι))) ∧
      ∃ w ∈ Submodule.span ℂ (y '' (D j : Set ι)),
        w ∈ Submodule.span ℂ (y '' (R j : Set ι)) ∧
        ∃ H : (Fin b → ℂ) →ₗ[ℂ] ℂ, H w = 1 ∧ H (y (j₀ j)) = 1 ∧
          ∀ z ∈ Submodule.span ℂ (y '' (((D j).erase (j₀ j) : Finset ι) : Set ι)), H z = 0) := by
  let hD := selected_generic_all_independent D hd
  let hR := selected_generic_all_independent (fun j => insert (j₀ j) (R j)) hr
  let hU := selected_generic_all (fun j => (D j).erase (j₀ j) ∪ R j) h
  apply Contact.Generic.mono (Contact.Generic.and (Contact.Generic.and hD hR) hU)
  intro p hp j
  let y := fun t k => p (t,k)
  refine ⟨insert_notMem y _ _ (hn j) (hp.1.2 j),?_⟩
  apply common_direction_functional y _ _ _ _ (hj j) (erase_notMem y _ _ (hj j) (hp.1.1 j))
  simpa only [← Submodule.span_union, ← Set.image_union, ← Finset.coe_union] using hp.2 j
#print axioms hard_old_marks
end
end RectangularH3.G59
