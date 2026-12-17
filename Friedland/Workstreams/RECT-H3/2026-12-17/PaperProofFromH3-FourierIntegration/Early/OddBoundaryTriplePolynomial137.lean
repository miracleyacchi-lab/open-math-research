import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The degree-one divisor obstruction in the even-u part of the 3D
BOUNDARY block. This isolates the determinant nonvanishing step after
three marked residuals have the indicated support and nonproportionality. -/
namespace RectangularH3.OddBoundary137

open MvPolynomial

private theorem neq_zero_deg_one {V : Type*} {p : MvPolynomial V ℂ}
    (hp : p.totalDegree=1) : p≠0 := by
  intro h
  simp [h] at hp

private theorem prime_deg_one {V : Type*} {p : MvPolynomial V ℂ}
    (hp : p.totalDegree=1) : Prime p := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨?_,?_⟩
  · intro h
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  · intro x y hxy
    have hx : x≠0 := fun h => neq_zero_deg_one hp (by rw [hxy,h,zero_mul])
    have hy : y≠0 := fun h => neq_zero_deg_one hp (by rw [hxy,h,mul_zero])
    have hab : x.totalDegree+y.totalDegree=1 := by
      simpa only [hxy,totalDegree_mul_of_isDomain hx hy] using hp
    have hzero : x.totalDegree=0 ∨ y.totalDegree=0 := by omega
    rcases hzero with hi|hi
    · left
      let t := coeff 0 x
      have ht : x = C t := totalDegree_eq_zero_iff_eq_C.mp hi
      have htn : t≠0 := by
        intro hz
        apply hx
        simp [ht,hz]
      simpa [ht] using (isUnit_iff_ne_zero.mpr htn).map (C : ℂ →+* MvPolynomial V ℂ)
    · right
      let t := coeff 0 y
      have ht : y = C t := totalDegree_eq_zero_iff_eq_C.mp hi
      have htn : t≠0 := by
        intro hz
        apply hy
        simp [ht,hz]
      simpa [ht] using (isUnit_iff_ne_zero.mpr htn).map (C : ℂ →+* MvPolynomial V ℂ)

private theorem not_dvd_of_degree_one {V : Type*} {p q : MvPolynomial V ℂ}
    (hp : p.totalDegree=1) (hq : q.totalDegree=1) (h : ∀ t : ℂ, q ≠ p*C t) : ¬p∣q := by
  rintro ⟨s,hs⟩
  have hsn : s≠0 := fun hz => neq_zero_deg_one hq (by rw [hs,hz,mul_zero])
  have hs₀ : s.totalDegree=0 := by
    rw [hs,totalDegree_mul_of_isDomain (neq_zero_deg_one hp) hsn,hp] at hq
    omega
  let t := coeff 0 s
  have ht : s = C t := totalDegree_eq_zero_iff_eq_C.mp hs₀
  exact h t (by rw [hs,ht])

/-- When rows are `(0,A,B)`, `(C,0,D)`, `(E,F,0)`, their determinant
is the two indicated products. Its nonvanishing is forced by the three
literal nonproportionality checks of BOUNDARY. -/
theorem triple_polynomial_nonzero {V : Type*} {A B C' D E F : MvPolynomial V ℂ}
    (hA : A.totalDegree=1) (hB : B.totalDegree=1)
    (hC : C'.totalDegree=1) (hF : F.totalDegree=1)
    (nhB : ∀ t : ℂ, B ≠ A*C t) (nhC : ∀ t : ℂ, C' ≠ A*C t)
    (nhF : ∀ t : ℂ, F ≠ A*C t) : A*D*E+B*C'*F≠0 := by
  intro he
  have hp := prime_deg_one hA
  have hh : A ∣ B*C'*F := by
    refine ⟨-(D*E),?_⟩
    linear_combination he
  rcases hp.dvd_mul.mp hh with hleft|hright
  · rcases hp.dvd_mul.mp hleft with h|h
    · exact not_dvd_of_degree_one hA hB nhB h
    · exact not_dvd_of_degree_one hA hC nhC h
  · exact not_dvd_of_degree_one hA hF nhF hright

/-- The two-term determinant gives a common evaluation, not simply
individual nonzero evaluations of each residual form. -/
theorem triple_polynomial_nonzero_at {V : Type*} {A B C' D E F : MvPolynomial V ℂ}
    (hA : A.totalDegree=1) (hB : B.totalDegree=1)
    (hC : C'.totalDegree=1) (hF : F.totalDegree=1)
    (nhB : ∀ t : ℂ, B ≠ A*C t) (nhC : ∀ t : ℂ, C' ≠ A*C t)
    (nhF : ∀ t : ℂ, F ≠ A*C t) :
    ∃ v : V→ℂ, eval v A * eval v D * eval v E + eval v B * eval v C' * eval v F ≠0 := by
  by_contra! h
  apply triple_polynomial_nonzero hA hB hC hF nhB nhC nhF (D:=D) (E:=E)
  apply MvPolynomial.funext
  intro v
  simpa only [map_add,map_mul,map_zero] using h v

#print axioms triple_polynomial_nonzero
#print axioms triple_polynomial_nonzero_at
end RectangularH3.OddBoundary137
