import ThirdG8ChartProjection1552
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace RectangularH3.ThirdG9
open MvPolynomial
variable {K : Type*} [Field K] [Infinite K]

/-- Nonzero multivariate polynomial has a point over the original infinite
base field. Here the finite target coordinates are the actual recipient
variables, not variables in an extension field. -/
theorem donor_nonzero_has_basepoint {n : Nat} (P : MvPolynomial (Fin n) K)
    (hp : P ≠ 0) : ∃ t, eval t P ≠ 0 := by
  induction n with
  | zero =>
    use 0
    contrapose hp
    ext d
    simpa only [Subsingleton.elim d 0, eval_zero, coeff_zero] using! hp
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i : Nat, (MvPolynomial.finSuccEquiv K n P).coeff i ≠ 0 := by
      contrapose! hp
      exact (MvPolynomial.finSuccEquiv _ _).injective (Polynomial.ext (by simpa using hp))
    obtain ⟨t,ht⟩ := ih _ hi
    let Q := Polynomial.map (eval t) (MvPolynomial.finSuccEquiv K n P)
    have hQ : Q ≠ 0 := by
      intro hz
      apply ht
      rw [← Polynomial.coeff_map, ← show Q = Polynomial.map (eval t) (MvPolynomial.finSuccEquiv K n P) from rfl,
        hz, Polynomial.coeff_zero]
    have hdeg : Q.natDegree < Cardinal.mk K :=
      (Cardinal.natCast_lt_aleph0 (n := Q.natDegree)).trans_le (Cardinal.aleph0_le_mk K)
    obtain ⟨a,ha⟩ := Q.exists_eval_ne_zero_of_natDegree_lt_card hQ hdeg
    refine ⟨Fin.cons a t, ?_⟩
    rwa [eval_eq_eval_mv_eval']

/-- If a finite family of strictly smaller charts covers every bad point
from every recipient, a single original point avoids all of them. -/
theorem donor_common_avoids_finite_charts {C : Type*} [Fintype C] {n : Nat}
    (m : C → Nat) (hm : ∀ c, m c < n)
    (d : ∀ c, MvPolynomial (Fin (m c)) K) (hd : ∀ c, d c ≠ 0)
    (f : ∀ c, Fin n → Localization.Away (d c)) :
    ∃ x : Fin n → K, ∀ (c : C) (t : Fin (m c) → K) (ht : eval t (d c) ≠ 0),
      (fun j => (IsLocalization.Away.liftAlgHom (S := Localization.Away (d c)) (d c)
        (f := aeval t) (isUnit_iff_ne_zero.mpr ht)) (f c j)) ≠ x := by
  obtain ⟨P,hP,hbad⟩ := donor_finite_chart_projection m hm d hd f
  obtain ⟨x,hx⟩ := donor_nonzero_has_basepoint P hP
  exact ⟨x, fun c t ht h => hx (h ▸ hbad c t ht)⟩

#print axioms donor_common_avoids_finite_charts
end RectangularH3.ThirdG9
