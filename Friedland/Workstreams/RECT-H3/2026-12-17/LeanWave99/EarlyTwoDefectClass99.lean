import Mathlib.Order.Fin.Basic

namespace RectangularH3.EarlyTransport46

/-- Labels of the paper's two positive defect classes, with exact weights
1 and 2. Index zero is the defect-one class, not a class of weight zero. -/
def twoDefectClass99 {I : Type*} (δ : I → ℕ)
    (h : ∀ i, 1 ≤ δ i ∧ δ i ≤ 2) (i : I) : Fin 2 :=
  ⟨δ i - 1, by have hi := (h i).2; omega⟩

theorem twoDefectClass_weight99 {I : Type*} (δ : I → ℕ)
    (h : ∀ i, 1 ≤ δ i ∧ δ i ≤ 2) (i : I) :
    (twoDefectClass99 δ h i).val + 1 = δ i := by
  change δ i-1+1=δ i
  have hi := (h i).1
  omega

#print axioms twoDefectClass_weight99
end RectangularH3.EarlyTransport46
