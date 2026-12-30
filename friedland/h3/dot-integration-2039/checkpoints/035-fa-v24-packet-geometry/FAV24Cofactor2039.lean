import FAV24Cancel2039
import Mathlib.LinearAlgebra.Matrix.Adjugate

open RectangularH3 Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
noncomputable section

variable {R : Type*} [CommRing R]
variable {r b : ℕ}

/-- The full actual basis consists of the unselected owner marks and all
next-owner marks. The formula is polynomial, including on singular bases;
the actual nonzero determinant is imposed only for the rank witness. -/
def packetBasis2039 (Y : Fin r → Fin b → R) (m : Fin b → Fin r) :
    Matrix (Fin b) (Fin b) R := fun i j=>Y (m i) j

def packetCofactor2039 (Y : Fin r → Fin b → R) (m : Fin b → Fin r)
    (s : Fin r) : Fin b → R :=
  Matrix.vecMul (Y s) (packetBasis2039 Y m).adjugate

theorem packetCofactorMass2039 (Y : Fin r → Fin b → R) (m : Fin b → Fin r)
    (s : Fin r) (k : Fin b) :
    ∑ i,packetCofactor2039 Y m s i*Y (m i) k =
      (packetBasis2039 Y m).det*Y s k := by
  change Matrix.vecMul (Matrix.vecMul (Y s) (packetBasis2039 Y m).adjugate)
    (packetBasis2039 Y m) k=_
  rw [Matrix.vecMul_vecMul,Matrix.adjugate_mul]
  simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]

/-- These two coefficient lists on the actual chosen basis partition the
same cofactor relation, not two separately selected quotient relations. -/
theorem packetCofactorSplit2039 (Y : Fin r → Fin b → R) (m : Fin b → Fin r)
    (s : Fin r) (src : Fin b → Bool) (k : Fin b) :
    (packetBasis2039 Y m).det*Y s k -
      (∑ i, if src i then packetCofactor2039 Y m s i*Y (m i) k else 0) =
      (∑ i, if src i then 0 else packetCofactor2039 Y m s i*Y (m i) k) := by
  rw [←packetCofactorMass2039 Y m s k]
  apply sub_eq_iff_eq_add.mpr
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

variable {S : Type*} [CommRing S]

/-- Cofactor and determinant have a literal specialization route; no
denominator and no dependent object choice are used in common-open gluing. -/
theorem packetCofactorMap2039 (f : R →+* S)
    (Y : Fin r → Fin b → R) (m : Fin b → Fin r) (s : Fin r) :
    (fun i=>f (packetCofactor2039 Y m s i)) =
      packetCofactor2039 (fun i j=>f (Y i j)) m s := by
  funext i
  simp only [packetCofactor2039,Matrix.vecMul,dotProduct,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h := f.map_adjugate (packetBasis2039 Y m)
  exact congrFun (congrFun h j) i

#print axioms packetCofactorMass2039
#print axioms packetCofactorSplit2039
#print axioms packetCofactorMap2039
end
end RectangularH3.FA2039S
