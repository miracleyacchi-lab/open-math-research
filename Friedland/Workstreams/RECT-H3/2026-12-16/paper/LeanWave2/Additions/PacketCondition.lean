import PacketSlots

/-! Reverse step with genuine projected columns and unchanged full-map data.
All matrices use row vectors for labels; Q is the receiving projection. -/
namespace RectangularH3.Packet

open Matrix

variable {b m s k kf : ℕ}

/-- The same raw matrix can be conditioned on its full-map coordinates
while all the slots are extended simultaneously. The equation U*F=0
expresses that the already fixed successor rows are killed by F.
A left inverse to U*Q means their receiving projections span. -/
theorem conditioned_slots {ι : Type*} [Fintype ι] {p n : ι → ℕ}
    (B : ∀ i, Matrix (Fin (p i)) (Fin k) ℂ) (A : ∀ i, Matrix (Fin (n i)) (Fin m) ℂ)
    (hb : ∀ i, Function.Surjective (B i).mulVec)
    (ha : ∀ i, Function.Surjective (A i).mulVec)
    (hw : ∀ i, p i + n i ≤ k)
    (Y₀ : Matrix (Fin m) (Fin b) ℂ)
    (U : Matrix (Fin s) (Fin b) ℂ)
    (F : Matrix (Fin b) (Fin kf) ℂ) (Q : Matrix (Fin b) (Fin k) ℂ)
    (hf : U * F = 0) (hq : ∃ L : Matrix (Fin k) (Fin s) ℂ, L * (U * Q) = 1) :
    ∃ Y : Matrix (Fin m) (Fin b) ℂ, Y * F = Y₀ * F ∧
      ∀ i, Function.Surjective (stackRows (B i) (A i * (Y * Q))).mulVec := by
  obtain ⟨Z,hZ⟩ := simultaneous_slots B A hb ha hw
  obtain ⟨L,hL⟩ := hq
  let Y := Y₀ + (Z - Y₀ * Q) * L * U
  have hF : Y * F = Y₀ * F := by
    unfold Y
    rw [Matrix.add_mul,Matrix.mul_assoc _ U F,hf,Matrix.mul_zero,add_zero]
  have hQ : Y * Q = Z := by
    unfold Y
    rw [Matrix.add_mul,Matrix.mul_assoc _ U Q,Matrix.mul_assoc _ L _,hL,
      Matrix.mul_one,add_sub_cancel]
  exact ⟨Y,hF,fun i => by rw [hQ]; exact hZ i⟩

#print axioms conditioned_slots

end RectangularH3.Packet
