import CoreFanRecordDominance286
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FieldSimp

/-! Clear the pullback of any target polynomial on a rational record
chart having one denominator. No degree or dimension bound is needed. -/
namespace RectangularH3.FortyEight.SmallWide
open MvPolynomial Matrix
open RectangularH3.Contact

variable {K σ τ I J : Type*} [Field K]

noncomputable def fanRecordGuardNum286 (D : MvPolynomial σ K)
    (A : τ → MvPolynomial σ K) (P : MvPolynomial τ K) : MvPolynomial σ K :=
  ∑ s ∈ P.support, C (P.coeff s) *
    D ^ (P.totalDegree - s.sum (fun _ e => e)) *
    ∏ i ∈ s.support, A i ^ s i

theorem fan_record_guard_clear286 (D : MvPolynomial σ K)
    (A : τ → MvPolynomial σ K) (P : MvPolynomial τ K)
    (x : σ → K) (hx : eval x D ≠ 0) :
    eval x (fanRecordGuardNum286 D A P) =
      eval x D ^ P.totalDegree * eval (fun i => eval x (A i) / eval x D) P := by
  classical
  rw [fanRecordGuardNum286, MvPolynomial.eval_eq _ P, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [map_mul, map_pow, eval_C, map_prod, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hle := MvPolynomial.le_totalDegree hs
  have hD : eval x D ^ P.totalDegree =
      eval x D ^ (P.totalDegree - s.sum (fun _ e => e)) *
        eval x D ^ s.sum (fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  change _ = _ * (_ * (_ / eval x D ^ s.sum (fun _ e => e)))
  rw [hD]
  field_simp

theorem fan_rational_record_aligned_derivative286 [Infinite K] [Fintype I] [Fintype J]
    (D : MvPolynomial σ K) (A : τ → MvPolynomial σ K)
    (dense : ∀ P : MvPolynomial τ K, P ≠ 0 →
      ∃ x : σ → K, eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0)
    (P : MvPolynomial τ K) (hp : P ≠ 0)
    (actual : (σ → K) → Prop) (hActual : Generic actual)
    (M : Matrix I J (MvPolynomial σ K))
    (drec : (σ → K) → Matrix I J K) (e : ℕ)
    (hDerivative : ∀ x, eval x D ≠ 0 →
      M.map (eval x) = eval x D ^ e • drec x)
    (seed : ∃ x, eval x D ≠ 0 ∧ Function.Surjective (drec x).mulVec) :
    ∃ x, actual x ∧ eval x D ≠ 0 ∧ eval (fun i => eval x (A i) / eval x D) P ≠ 0 ∧
      Function.Surjective (drec x).mulVec :=
  fan_record_aligned_derivative286 D _ dense P hp (fanRecordGuardNum286 D A P)
    P.totalDegree (fan_record_guard_clear286 D A P) actual hActual M drec e hDerivative seed

#print axioms fan_rational_record_aligned_derivative286
end RectangularH3.FortyEight.SmallWide
