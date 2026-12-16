import TiltG59
namespace RectangularH3.G59
noncomputable section
open scoped BigOperators
def diffLabel {a : ℕ} (i j₀ : Fin a) (h : j₀ ≠ i) :
    Fin (a-2) ≃ {j : Fin a // j ≠ i ∧ j ≠ j₀} := by
  classical
  apply Equiv.symm
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_of_subtype ((Finset.univ.erase i).erase j₀)]
  · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
    · simp; omega
    · exact Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  · intro j
    simp [and_comm]
end
end RectangularH3.G59
