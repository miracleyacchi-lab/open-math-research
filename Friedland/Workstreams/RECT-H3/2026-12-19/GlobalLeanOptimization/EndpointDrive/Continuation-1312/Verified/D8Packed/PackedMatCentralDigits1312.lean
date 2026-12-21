import PackedMatPolyUse1312
import G29KrylovTemporalDigits
import BandWidePairWords1139

namespace RectangularH3.Krylov
open Polynomial RectangularH3.Packet.G29Packed
open scoped BigOperators

theorem polynomial_prefix_digit1312 {B m : Nat} (hB : 0 < B)
    (P : Nat[X]) (hP : ∀ k < m, P.coeff k < B) (i : Fin m) :
    digit B (P.eval B) i.val = P.coeff i.val := by
  let w := P.eval B % B^m
  have hw : w < B^m := Nat.mod_lt _ (pow_pos hB _)
  have hd : pack B (List.ofFn fun k : Fin m => digit B w k.val) = w := by
    unfold digit
    rw [RectangularH3.LowDeficit.BAND.band_pack_div_digits1139, Nat.mod_eq_of_lt hw]
  have he : pack B (List.ofFn fun k : Fin m => digit B w k.val) =
      pack B (List.ofFn fun k : Fin m => P.coeff k.val) :=
    hd.trans (eval_mod_eq_pack P hP)
  have hf := (pack_ofFn_eq_iff hB _ _ (fun _ => Nat.mod_lt _ hB) (fun k => hP k.val k.isLt)).mp he
  rw [← digit_of_prefix hB i.isLt]
  exact congrFun hf i

/-- Central-only certificate for a tile. Off-centre lanes are used solely
for the no-carry bound; the certificate need not store their residues or quotients. -/
theorem spaced_matmul_central_digits_zmod1312 {m n q L base width s p : Nat}
    (A : Fin m → Fin n → Nat) (B : Fin n → Fin q → Nat)
    (ii : Fin s → Fin m) (jj : Fin s → Fin q)
    (R Q : Fin s → Nat) (hbase : 0 < base) (hL : 2*n-1 ≤ L)
    (hx : ∀ t < width, ((spacedLeft A q L)*(spacedRight B L)).coeff t < base)
    (ht : ∀ k, ((ii k).val*q+(jj k).val)*L+(n-1) < width)
    (hR : ∀ k, R k < p) (hQ : ∀ k, R k+p*Q k < base)
    (hv : pack base (List.ofFn fun k => digit base
        ((∑ i : Fin m, ∑ l : Fin n, A i l * base^(i.val*q*L+l.val))*
          (∑ j : Fin q, ∑ l : Fin n, B l j * base^(j.val*L+(n-1-l.val))))
        (((ii k).val*q+(jj k).val)*L+(n-1))) =
      pack base (List.ofFn R) + p * pack base (List.ofFn Q)) :
    ∀ k, (∑ l : Fin n, (A (ii k) l : ZMod p) * (B l (jj k) : ZMod p)) =
      (R k : ZMod p) := by
  let S := (spacedLeft A q L)*(spacedRight B L)
  let f (k : Fin s) := digit base (S.eval base) (((ii k).val*q+(jj k).val)*L+(n-1))
  have he : pack base (List.ofFn f) = pack base (List.ofFn R) + p*pack base (List.ofFn Q) := by
    simpa [S,f,spacedLeft,spacedRight,eval_finsetSum,eval_monomial,mul_comm] using hv
  intro k
  have h := zmod_product_row_of_exact_pack (I := Unit) hbase
    (fun _ => 1) (fun _ => f) R Q (fun k => by
      simpa only [Fintype.sum_unique, one_mul] using (show f k < base from Nat.mod_lt _ hbase))
    hR hQ (by simpa using he) k
  have hf : f k = ∑ l : Fin n, A (ii k) l * B l (jj k) := by
    exact (polynomial_prefix_digit1312 hbase S hx ⟨_,ht k⟩).trans
      (spaced_mul_central_coeff1312 A B hL (ii k) (jj k))
  simpa only [Fintype.sum_unique, Nat.cast_one, one_mul, hf, Nat.cast_sum, Nat.cast_mul] using h

#print axioms spaced_matmul_central_digits_zmod1312
end RectangularH3.Krylov
