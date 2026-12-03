import Mathlib

/-! UNCOMPILED helper candidates for THEOREM.md. Not a submission of the
Friedland conjecture. The coordinate-packing, open-intersection and
surjective-differential arguments still require formalization. -/
namespace FriedlandMixedPair

/-- The leading mixed determinant is nonzero. -/
theorem mixed_det_constant {R : Type*} [CommRing R] [IsDomain R]
    (alpha beta : R) (ha : alpha ≠ 0) (hb : beta ≠ 0) :
    (0 : R) * 0 - alpha * beta ≠ 0 := by
  simpa using neg_ne_zero.mpr (mul_ne_zero ha hb)

/-- Normalizing the donor diagonal is legal away from parameter zero. -/
theorem normalize_donor {K : Type*} [Field K]
    (e x : K) (he : e ≠ 0) : e*x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left he
  · intro h
    simp [h]

/-- A nonzero constant coefficient certifies a nonzero minor polynomial. -/
theorem coeff_zero_certificate {R : Type*} [Semiring R]
    (f : Polynomial R) (h : f.coeff 0 ≠ 0) : f ≠ 0 := by
  intro hz
  apply h
  simp [hz]

def raw (a b r t : ℤ) : ℤ := (a-t)*(b-t)-(r-t)

theorem band_deficits (a b : ℤ) :
    raw a b ((a-2)*(b-2)+1) 1 = a+b-3 ∧
    raw a b ((a-2)*(b-2)+1) 2 = 1 := by
  unfold raw
  constructor <;> ring

theorem perfect_band (a b l r c : ℤ)
    (hr : r = (a-2)*(b-2)+1)
    (hl : r = l*(2*(a+b-2)-1))
    (hc : c = l*(a+b-2)) :
    r*(a+b+c-2) = a*b*c := by
  rw [hc]
  have hD : a*b = (l+1)*(2*(a+b-2)-1) := by
    calc
      a*b = r + (2*(a+b-2)-1) := by rw [hr]; ring
      _ = (l+1)*(2*(a+b-2)-1) := by rw [hl]; ring
  calc
    r*(a+b+l*(a+b-2)-2) =
        (l*(2*(a+b-2)-1))*(a+b+l*(a+b-2)-2) := by rw [← hl]
    _ = ((l+1)*(2*(a+b-2)-1))*(l*(a+b-2)) := by ring
    _ = a*b*(l*(a+b-2)) := by rw [← hD]

theorem odd_packing (P Q : ℤ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    P+Q ≤ P*Q := by
  have h := mul_nonneg (show 0 ≤ P-2 by omega) (show 0 ≤ Q-2 by omega)
  nlinarith

theorem even_packing_odd_axes (P Q : ℤ) (hP : 3 ≤ P) (hQ : 4 ≤ Q) :
    P+Q-1 ≤ P*(Q-2) := by
  have h := mul_nonneg (show 0 ≤ P-3 by omega) (show 0 ≤ Q-4 by omega)
  nlinarith

theorem even_packing_even_axes (P Q : ℤ) (hP : 3 ≤ P) (hQ : 3 ≤ Q) :
    P+Q ≤ P*(Q-1) := by
  have h := mul_nonneg (show 0 ≤ P-3 by omega) (show 0 ≤ Q-3 by omega)
  nlinarith

theorem explicit_even_family_identity (t : ℤ) :
    ((4*t+3)-2)*((2*t+1)*(8*t+1)-2)+1 =
    2*t*(2*(16*t^2+14*t+2)-1) := by ring

end FriedlandMixedPair
