import G29PackedProductRow

namespace RectangularH3.Packet.G29Packed
open scoped BigOperators

/-- Deterministic integer packed row-batch matrix product. The same packed
right rows can be reused by every row and by other products. This theorem
never infers digit equality from a packed identity without carry bounds. -/
theorem zmod_matmul_of_exact_packed_rows1312
    {I J : Type*} [Fintype J] {n B p : Nat} (hB : 0 < B)
    (A : I → J → Nat) (C : J → Fin n → Nat)
    (R Q : I → Fin n → Nat) (w : J → Nat)
    (hw : ∀ j, pack B (List.ofFn (C j)) = w j)
    (hraw : ∀ i k, (∑ j : J, A i j * C j k) < B)
    (hres : ∀ i k, R i k < p)
    (hfit : ∀ i k, R i k + p * Q i k < B)
    (hpack : ∀ i, (∑ j : J, A i j * w j) =
      pack B (List.ofFn (R i)) + p * pack B (List.ofFn (Q i))) :
    ∀ i k, (∑ j : J, (A i j : ZMod p) * (C j k : ZMod p)) = (R i k : ZMod p) := by
  intro i k
  exact zmod_product_row_of_exact_pack hB (A i) C (R i) (Q i)
    (hraw i) (hres i) (hfit i) (by simpa only [hw] using hpack i) k

#print axioms zmod_matmul_of_exact_packed_rows1312
end RectangularH3.Packet.G29Packed
