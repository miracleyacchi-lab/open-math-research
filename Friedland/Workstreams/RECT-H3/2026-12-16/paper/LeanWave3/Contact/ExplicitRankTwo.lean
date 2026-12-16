import ContactMoments
import ContactRankTwo
import Mathlib.Data.Nat.Basic

/-! A concrete family of 2(a+b-2) actual pair-product tests.
This is a witness, not an assertion of Zariski genericity. -/
namespace RectangularH3.Contact

open scoped BigOperators

theorem moment_weights_injective {K : Type*} [Field K] [CharZero K] {a : ℕ} :
    Function.Injective fun i : Fin a => (2 : K)^i.val := by
  intro i j he
  apply Fin.ext
  apply Nat.pow_right_injective (a := 2) (by decide)
  apply (Nat.cast_injective (R := K))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using he

theorem concrete_kills_minor_cone {K : Type*} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a+b)
    (M : Fin a × Fin b → K)
    (htest : ∀ r : MomentLabel a b, ∑ p : Fin a × Fin b,
      momentX (2 : K) r p.1 * momentY r p.2 * M p = 0)
    (hm : ∀ p q r, (selectedMinor M p q r).det = 0) : M = 0 := by
  classical
  have hM := concrete_moments (fun i j => M (i,j)) (2 : K) ha hb hsize htest
  funext p
  apply zero_of_moments_of_minors _ moment_weights_injective M ?_ ?_ hm p
  · intro d
    have he := congrArg (fun P : Polynomial K => P.coeff d) hM.1
    rw [moments_coeff, Polynomial.coeff_zero] at he
    refine Eq.trans ?_ he
    apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro p _
    by_cases hx : p.1.val + p.2.val = d <;> simp [diagIndex,hx]
  · intro d
    have he := congrArg (fun P : Polynomial K => P.coeff d) hM.2
    rw [moments_coeff, Polynomial.coeff_zero] at he
    refine Eq.trans ?_ he
    apply Finset.sum_congr (Finset.ext (fun _ => by simp))
    intro p _
    by_cases hx : p.1.val + p.2.val = d <;> simp [diagIndex,hx]

theorem rank_two_moment_points {K : Type*} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a+b)
    (x x' : Fin a → K) (y y' : Fin b → K)
    (h : ∀ r : MomentLabel a b, ∑ p : Fin a × Fin b,
      momentX (2 : K) r p.1 * momentY r p.2 *
        (x p.1*y p.2-x' p.1*y' p.2) = 0) :
    ∀ p : Fin a × Fin b, x p.1*y p.2=x' p.1*y' p.2 := by
  let M : Fin a × Fin b → K := fun p => x p.1*y p.2-x' p.1*y' p.2
  have hz : M=0 := by
    apply concrete_kills_minor_cone ha hb hsize M h
    intro p q r
    rw [Matrix.det_fin_three]
    simp [selectedMinor,M]
    ring
  intro p
  exact sub_eq_zero.mp (congrFun hz p)

#print axioms concrete_kills_minor_cone
#print axioms rank_two_moment_points
end RectangularH3.Contact
