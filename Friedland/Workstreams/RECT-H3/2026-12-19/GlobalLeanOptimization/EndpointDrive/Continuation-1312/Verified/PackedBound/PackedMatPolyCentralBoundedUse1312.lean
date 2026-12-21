import PackedMatPolyBounds1312
import PackedMatCentralDigits1312

namespace RectangularH3.Krylov
open Polynomial RectangularH3.Packet.G29Packed
open scoped BigOperators

/-- Central-only finite-field product certificate with automatic no-carry
bounds. Neither off-centre residues nor a blanket inequality over
individual coefficients are certificate inputs. -/
theorem spaced_central_zmod_of_uniform_bounds1312
    {m n q L base width s p M Z : Nat}
    (A : Fin m → Fin n → Nat) (B : Fin n → Fin q → Nat)
    (ii : Fin s → Fin m) (jj : Fin s → Fin q)
    (R Q : Fin s → Nat) (hp : 0<p) (hL : 2*n-1 ≤ L)
    (hA : ∀ i k, A i k ≤ M) (hB : ∀ k j, B k j ≤ M)
    (hguard : n*(M*M)<base)
    (ht : ∀ k, ((ii k).val*q+(jj k).val)*L+(n-1) < width)
    (hR : ∀ k, R k < p) (hQ : ∀ k, Q k ≤ Z)
    (hQR : p-1+p*Z < base)
    (hv : pack base (List.ofFn fun k => digit base
        ((∑ i : Fin m, ∑ l : Fin n, A i l * base^(i.val*q*L+l.val))*
          (∑ j : Fin q, ∑ l : Fin n, B l j * base^(j.val*L+(n-1-l.val))))
        (((ii k).val*q+(jj k).val)*L+(n-1))) =
      pack base (List.ofFn R) + p * pack base (List.ofFn Q)) :
    ∀ k, (∑ l : Fin n, (A (ii k) l : ZMod p) * (B l (jj k) : ZMod p)) =
      (R k : ZMod p) := by
  apply spaced_matmul_central_digits_zmod1312 A B ii jj R Q
    ((Nat.zero_le _).trans_lt hguard) hL _ ht hR _ hv
  · exact fun t _ => (spaced_mul_coeff_le1312 A B hL hA hB t).trans_lt hguard
  · intro k
    have hr : R k ≤ p-1 := by have := hR k; omega
    exact (Nat.add_le_add hr (Nat.mul_le_mul_left _ (hQ k))).trans_lt hQR

#print axioms spaced_central_zmod_of_uniform_bounds1312
end RectangularH3.Krylov
