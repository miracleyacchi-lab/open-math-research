import ProjectiveBlockChart
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.NatAntidiagonal

/-! The genuine quotient chart is rational, but both its normalization
and its first-order directions can be tested polynomially. The adjugate
is just the clearing of the common chart denominator. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K I D J X Y : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Polynomial numerator of the literal quotient in a basis chart. -/
def quotientNumerator {R : Type*} [CommRing R] (S : Matrix D I R) (B : Matrix I I R) :
    Matrix D I R := S*B.adjugate

theorem numerator_times {R : Type*} [CommRing R] (S : Matrix D I R) (B : Matrix I I R) :
    quotientNumerator S B * B = B.det • S := by
  rw [quotientNumerator,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]

/-- At an invertible chart the numerator is a nonzero scalar multiple of
the actual quotient with the chosen frame. -/
theorem numerator_spec (S : Matrix D I K) (B J : Matrix I I K) (hBJ : B*J=1) :
    quotientNumerator S B = B.det • (S*J) := by
  have h := congrArg (fun M : Matrix D I K => M*J) (numerator_times S B)
  rwa [Matrix.mul_assoc,hBJ,Matrix.mul_one,Matrix.smul_mul] at h

/-- All owner columns are killed identically, before choosing any
auxiliary rank-condition specializations. -/
theorem numerator_kills_column {R : Type*} [CommRing R]
    (S : Matrix D I R) (B : Matrix I I R) (i : I) (h : S.col i=0) :
    quotientNumerator S B *ᵥ B.col i = 0 := by
  change (quotientNumerator S B * B).col i = 0
  rw [numerator_times]
  funext d
  have hd : S d i = 0 := congrFun h d
  simp [Matrix.col_apply,Matrix.smul_apply,hd]

def pCoeff (n : ℕ) (P : Matrix J D (Polynomial K)) : Matrix J D K :=
  of fun j d => (P j d).coeff n

omit [DecidableEq I] in
theorem pCoeff_mul_zero (A : Matrix D I (Polynomial K)) (B : Matrix I J (Polynomial K)) :
    pCoeff 0 (A*B) = pCoeff 0 A * pCoeff 0 B := by
  ext d j
  simp [pCoeff,Matrix.mul_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_mul]
omit [DecidableEq I] in
theorem pCoeff_mul_one (A : Matrix D I (Polynomial K)) (B : Matrix I J (Polynomial K)) :
    pCoeff 1 (A*B) = pCoeff 1 A * pCoeff 0 B + pCoeff 0 A * pCoeff 1 B := by
  have h1 : (Finset.antidiagonal 1 : Finset (ℕ×ℕ)) = {(0,1),(1,0)} := by decide
  ext d j
  simp only [pCoeff,Matrix.of_apply,Matrix.mul_apply,Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul,h1,Finset.sum_insert,Finset.mem_singleton,Prod.mk.injEq,
    zero_ne_one,false_and,not_false_eq_true,Finset.sum_singleton,
    Matrix.add_apply,Finset.sum_add_distrib]
  exact add_comm _ _

omit [Fintype I] [DecidableEq I] in
theorem pCoeff_smul_const (n : ℕ) (r : Polynomial K) (S : Matrix D I K) :
    pCoeff n (r • S.map Polynomial.C) = r.coeff n • S := by
  ext d i
  simp [pCoeff,Polynomial.coeff_mul_C,smul_eq_mul]

/-- Use the exact chart identity to differentiate the true quotient
numerator. det' is an ordinary scalar frame variation. The other term
is *exactly* the genuine moving-product direction used in Wave 16. -/
theorem numerator_derivative (S : Matrix D I K) (B : Matrix I I (Polynomial K))
    (G : Matrix I I K) (hG : pCoeff 0 B * G=1) :
    pCoeff 1 (quotientNumerator (S.map Polynomial.C) B) =
      B.det.coeff 1 • (S*G) -
      pCoeff 0 (quotientNumerator (S.map Polynomial.C) B) * pCoeff 1 B * G := by
  have hp := congrArg (pCoeff 1) (numerator_times (S.map Polynomial.C) B)
  rw [pCoeff_mul_one,pCoeff_smul_const] at hp
  have hh := congrArg (fun M : Matrix D I K => M*G) hp
  rw [Matrix.add_mul,Matrix.mul_assoc _ (pCoeff 0 B),hG,Matrix.mul_one,
    Matrix.smul_mul] at hh
  exact eq_sub_of_add_eq hh

#print axioms numerator_spec
#print axioms numerator_kills_column
#print axioms numerator_derivative
end
end RectangularH3.Projective
