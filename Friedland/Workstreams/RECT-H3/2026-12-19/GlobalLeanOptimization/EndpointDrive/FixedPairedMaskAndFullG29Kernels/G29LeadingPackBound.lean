import G29PackedMatrixTile
namespace RectangularH3.External.G29
open scoped BigOperators
/-- For two leading 1103-square factors with canonical residues, the exact
integer dot products fit into 31 bits, before reduction. -/
theorem leading_digit_lt_radix31 (x y : Fin 1103 → Nat)
    (hx : ∀ i, x i < 1009) (hy : ∀ i, y i < 1009) :
    (∑ i, x i * y i) < 2^31 := by
  have h : (∑ i, x i*y i) ≤ ∑ _ : Fin 1103, 1008*1008 := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul (by have := hx i; omega) (by have := hy i; omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact lt_of_le_of_lt h (by decide)
#print axioms leading_digit_lt_radix31
end RectangularH3.External.G29

namespace RectangularH3.Packet.G29Packed
open scoped BigOperators

theorem packRows_outer_exact (B : Nat) {m n : Nat} (x : Fin m → Nat) (y : Fin n → Nat) :
    packRows B (fun i j => x i * y j) =
      pack (B^n) (List.ofFn x) * pack B (List.ofFn y) := by
  simpa using (packRows_product (I := Fin 1) B (fun i _ => x i) (fun _ j => y j))

theorem leading_padded_digit_lt_radix31 (x y : Fin 1103 → Nat)
    (hx : ∀ i, x i < 1009) (hy : ∀ i, y i < 1009) :
    (∑ i, x i * y i) + 1009*1008 < 2^31 := by
  have h : (∑ i, x i*y i) ≤ ∑ _ : Fin 1103, 1008*1008 := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul (by have := hx i; omega) (by have := hy i; omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right h _) (by decide)

#print axioms packRows_outer_exact
#print axioms leading_padded_digit_lt_radix31
end RectangularH3.Packet.G29Packed
