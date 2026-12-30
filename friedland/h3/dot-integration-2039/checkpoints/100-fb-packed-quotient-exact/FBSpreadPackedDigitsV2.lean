import FBRadixProduct
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

/-- Read low-width radix digits in one recursive pass and spread them into
    a larger radix. This is only an integer checking accelerator. -/
def spreadDigits (B0 B1 : Nat) : Nat→Nat→Nat
  | 0, _ => 0
  | n+1,z => z%B0+B1*spreadDigits B0 B1 n (z/B0)

theorem spreadDigits_eq_pack (B0 B1 n z : Nat) :
    spreadDigits B0 B1 n z = packNat B1 (radixDigit B0 z : Fin n→Nat) := by
  induction n generalizing z with
  | zero => simp [spreadDigits,packNat]
  | succ n ih =>
    rw [spreadDigits,packNat_succ,ih]
    have digit_eq : (fun i : Fin n => radixDigit B0 z i.succ) =
        (radixDigit B0 (z/B0) : Fin n→Nat) := by
      funext i
      unfold radixDigit
      rw [Fin.val_succ,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm B0]
    rw [digit_eq]
    simp [radixDigit]

/-- The same direct digit recurrence for a checked packed row dot product.
    Each recursive step reads exactly the next original low-width digit. -/
def packedRowDot (B : Nat) : (n : Nat) → Nat → (Fin n→Nat)→Nat
  | 0,_,_ => 0
  | n+1,z,v => (z%B)*v 0+packedRowDot B n (z/B) (fun i=>v i.succ)

theorem packedRowDot_eq_sum (B n z : Nat) (v : Fin n→Nat) :
    packedRowDot B n z v = ∑ i, radixDigit B z i*v i := by
  induction n generalizing z with
  | zero => simp [packedRowDot]
  | succ n ih =>
    rw [packedRowDot,Fin.sum_univ_succ,ih]
    have digit_eq (i : Fin n) : radixDigit B z i.succ =
        (radixDigit B (z/B) : Fin n→Nat) i := by
      unfold radixDigit
      rw [Fin.val_succ,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm B]
    have h0:radixDigit B z (0:Fin (n+1))=z%B:=by simp [radixDigit]
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [digit_eq]

#print axioms spreadDigits_eq_pack
#print axioms packedRowDot_eq_sum
end RectangularH3.FBOriginalV24
