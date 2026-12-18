import TwoTicketNormalizedRows188

namespace RectangularH3.SmallWide.Split186
open Matrix RectangularH3.SmallWide.RepChart153
noncomputable section

def normalizedSeat {F : Type*} [Field F] {r b h w u k₁ k₂ : ℕ}
    (Y : Matrix (Fin r) (Fin b) F) (er : Fin b ≃ Fin h ⊕ Fin w)
    (pure : Fin u → Fin r)
    (N₁ : Matrix (Fin k₁) (Fin b) F) (N₂ : Matrix (Fin k₂) (Fin b) F)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))
    (Ur : Matrix (Fin h) (Fin w) F) : Matrix (Fin w) (Fin w) F :=
  (Matrix.fromRows (Y.submatrix pure id) (Matrix.fromRows N₁ N₂)).submatrix order id *
    normalizedFrame er Ur

def ticketFactor {F u k₁ k₂ : Type*} [One F] (α β : F) : u ⊕ (k₁ ⊕ k₂) → F
  | .inl _ => 1
  | .inr (.inl _) => α
  | .inr (.inr _) => β

theorem ticketFactor_ne_zero {F u k₁ k₂ : Type*} [Field F] {α β : F}
    (hα : α ≠ 0) (hβ : β ≠ 0) (i : u ⊕ (k₁ ⊕ k₂)) : ticketFactor α β i ≠ 0 := by
  rcases i with i|(i|i)
  · exact one_ne_zero
  · exact hα
  · exact hβ

/-- The explicit archive need only agree with the normalized seat up to
row scaling. The actual determinants of the seven pivots are not used
in the comparison. -/
theorem twoTicketSeat_det_ne_of_normalized {F : Type*} [Field F] {r b h w u k₁ k₂ : ℕ}
    (Y : Matrix (Fin r) (Fin b) F) (receiver : Fin h → Fin r)
    (er : Fin b ≃ Fin h ⊕ Fin w) (pure : Fin u → Fin r)
    (T₁ N₁ : Matrix (Fin k₁) (Fin b) F) (T₂ N₂ : Matrix (Fin k₂) (Fin b) F)
    (order : Fin w ≃ Fin u ⊕ (Fin k₁ ⊕ Fin k₂))
    (Ur : Matrix (Fin h) (Fin w) F)
    (hr : pivotLeft (Y.submatrix receiver id) er * Ur = -pivotRight (Y.submatrix receiver id) er)
    (hdr : (pivotLeft (Y.submatrix receiver id) er).det ≠ 0)
    (α β : F) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h₁ : T₁ = α • N₁) (h₂ : T₂ = β • N₂)
    (C : Matrix (Fin w) (Fin w) F) (hC : C.det ≠ 0)
    (ρ : Fin w → F)
    (hCmp : ∀ i j, C i j = ρ i * normalizedSeat Y er pure N₁ N₂ order Ur i j) :
    (twoTicketSeat Y receiver er pure T₁ T₂ order).det ≠ 0 := by
  let f := fun i => (pivotLeft (Y.submatrix receiver id) er).det * ticketFactor α β (order i)
  have hf i : f i ≠ 0 := mul_ne_zero hdr (ticketFactor_ne_zero hα hβ _)
  have hn : (normalizedSeat Y er pure N₁ N₂ order Ur).det ≠ 0 := by
    apply det_ne_of_row_scale (fun _ => 1) ρ (fun _ => one_ne_zero) _ hC
    intro i j
    rw [one_mul,hCmp]
  have hA : ∀ i j, twoTicketSeat Y receiver er pure T₁ T₂ order i j =
      f i * normalizedSeat Y er pure N₁ N₂ order Ur i j := by
    intro i j
    unfold twoTicketSeat normalizedSeat
    rw [h₁,h₂,rawKernelFrame_of_normalized _ _ _ hr,Matrix.mul_smul]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.submatrix_apply]
    unfold f
    simp only [mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rcases order i with k|(k|k)
    · change (pivotLeft (Y.submatrix receiver id) er).det *
          (Y (pure k) l * normalizedFrame er Ur l j) =
        (pivotLeft (Y.submatrix receiver id) er).det *
          (1 * (Y (pure k) l * normalizedFrame er Ur l j))
      rw [one_mul]
    · change (pivotLeft (Y.submatrix receiver id) er).det *
          ((α * N₁ k l) * normalizedFrame er Ur l j) =
        (pivotLeft (Y.submatrix receiver id) er).det *
          (α * (N₁ k l * normalizedFrame er Ur l j))
      rw [mul_assoc α]
    · change (pivotLeft (Y.submatrix receiver id) er).det *
          ((β * N₂ k l) * normalizedFrame er Ur l j) =
        (pivotLeft (Y.submatrix receiver id) er).det *
          (β * (N₂ k l * normalizedFrame er Ur l j))
      rw [mul_assoc β]
  intro hz
  have h' : (Matrix.of (fun i j => f i * normalizedSeat Y er pure N₁ N₂ order Ur i j)).det = 0 := by
    have he : Matrix.of (fun i j => f i * normalizedSeat Y er pure N₁ N₂ order Ur i j) =
        twoTicketSeat Y receiver er pure T₁ T₂ order := by
      ext i j
      exact (hA i j).symm
    rwa [he]
  rw [Matrix.det_mul_column] at h'
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hf i) hn h'

#print axioms twoTicketSeat_det_ne_of_normalized
end
end RectangularH3.SmallWide.Split186
