import PackedMatPoly1312

namespace RectangularH3.Krylov
open Polynomial
open scoped BigOperators

/-- Single-product integer certificate for spaced tiles. The externally
computed digit stream S is not assumed correct: its complete no-carry
packed evaluation is compared to the actual product of both encodings. -/
theorem spaced_matmul_zmod1312
    {m n q L base width p : Nat}
    (A : Fin m → Fin n → Nat) (B : Fin n → Fin q → Nat)
    (R Q : Nat[X]) (hbase : 0 < base) (hL : 2*n-1 ≤ L)
    (hx : ∀ t < width, ((spacedLeft A q L)*(spacedRight B L)).coeff t < base)
    (hy : ∀ t < width, R.coeff t + p * Q.coeff t < base)
    (hv : ((∑ i : Fin m, ∑ k : Fin n, A i k * base^(i.val*q*L+k.val)) *
      (∑ j : Fin q, ∑ k : Fin n, B k j * base^(j.val*L+(n-1-k.val)))) % base^width =
      (R.eval base + p*Q.eval base) % base^width)
    (i : Fin m) (j : Fin q) (ht : (i.val*q+j.val)*L+(n-1) < width) :
    (∑ k : Fin n, (A i k : ZMod p) * (B k j : ZMod p)) =
      (R.coeff ((i.val*q+j.val)*L+(n-1)) : ZMod p) := by
  have hp : (((spacedLeft A q L)*(spacedRight B L)).eval base) % base^width =
      (R.eval base + p*Q.eval base) % base^width := by
    simpa [spacedLeft, spacedRight, eval_finsetSum, eval_monomial, mul_comm] using hv
  have hc := prefix_coeff_mod_of_packed_eval hbase _ R Q hx hy hp _ ht
  simp only [coeff_map, spaced_mul_central_coeff1312 A B hL, map_sum, map_mul] at hc
  exact hc

#print axioms spaced_matmul_zmod1312
end RectangularH3.Krylov
