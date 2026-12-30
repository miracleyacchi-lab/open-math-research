import FBProjectedRankOne
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24

/-- Checked unmodded packed product and independently identified right factor
    recover the modular product of the exact actual Nat matrices. -/
theorem packed_physical_product {m n k p : Nat} (B capA capC : Nat)
    (A : Fin m → Fin k → Nat) (C : Fin k → Fin n → Nat)
    (R : Fin m → Fin n → Nat) (PC : Fin k → Nat) (PD : Fin m → Nat)
    (pos : 0<B) (hcap : k*capA*capC < B)
    (ha : ∀ i j, A i j ≤ capA) (hc : ∀ i j, C i j ≤ capC)
    (right : ∀ i j, radixDigit B (PC i) j = C i j)
    (hcpack : ∀ i, PC i < B^n) (hdpack : ∀ i, PD i < B^n)
    (check : ∀ i, (∑ j, A i j * PC j) = PD i)
    (out : ∀ i j, radixDigit B (PD i) j % p = R i j) :
    ∀ i j, (∑ l, A i l * C l j)%p = R i j := by
  have hc' : ∀ (i : Fin k) (j : Fin n), radixDigit B (PC i) j ≤ capC := by
    intro i j
    rw [right]
    exact hc i j
  intro i j
  have x := radix_rect_product_digits B capA capC A PC PD pos hcap ha hc' hcpack hdpack check i j
  rw [←out i j, ←x]
  simp only [right]

/-- Literal rectangular Nat matrix reduced in ZMod p. -/
def natRectMatrix (p : Nat) {m n : Nat} (A : Fin m → Fin n → Nat) : Matrix (Fin m) (Fin n) (ZMod p) := fun i j => A i j

/-- Cast a verified literal Nat matrix product modulo p to the field. -/
theorem natMatrix_mod_product {m n k p : Nat}
    (A : Fin m → Fin k → Nat) (B : Fin k → Fin n → Nat) (R : Fin m → Fin n → Nat)
    (eq : ∀ i j, (∑ l, A i l * B l j)%p = R i j) :
    natRectMatrix p A * natRectMatrix p B = natRectMatrix p R := by
  ext i j
  have h := congrArg (fun t : Nat => (t : ZMod p)) (eq i j)
  simpa [natRectMatrix,Matrix.mul_apply] using h

#print axioms packed_physical_product
#print axioms natMatrix_mod_product
end RectangularH3.FBOriginalV24
