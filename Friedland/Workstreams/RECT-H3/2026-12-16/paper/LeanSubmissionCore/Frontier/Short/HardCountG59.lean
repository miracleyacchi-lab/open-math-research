import JointHardMarksG59
namespace RectangularH3.G59
noncomputable section
variable {ι : Type*} [DecidableEq ι] {b : ℕ}

/-- The matched-high / low G59 quotas give the three actual rank tests:
donor k+1, recipient plus the reserved mark k+1, and combined
unreserved list 2k. This joins the no-edge restriction to the
old-mark principal open without comparing abstract intersection sizes. -/
theorem hard_counts {J : Type*} (k : ℕ)
    (D R : J → Finset ι) (j₀ : J → ι)
    (hj : ∀ j, j₀ j ∈ D j) (hn : ∀ j, j₀ j ∉ R j)
    (hd : ∀ j, (D j).card = k+1) (hr : ∀ j, (R j).card = k)
    (hdisj : ∀ j, Disjoint ((D j).erase (j₀ j)) (R j))
    (h₁ : k+1 ≤ b) (h₂ : b ≤ 2*k) :
    (∀ j, (D j).card ≤ b) ∧
    (∀ j, (insert (j₀ j) (R j)).card ≤ b) ∧
    (∀ j, b ≤ ((D j).erase (j₀ j) ∪ R j).card) := by
  refine ⟨fun j => (hd j).le.trans h₁,?_,?_⟩
  · intro j
    rw [Finset.card_insert_of_notMem (hn j),hr]
    exact h₁
  · intro j
    rw [Finset.card_union_of_disjoint (hdisj j),Finset.card_erase_of_mem (hj j),hd,hr]
    omega

#print axioms hard_counts
end
end RectangularH3.G59
