import EvenDivisorHighMoment1302
namespace RectangularH3.EvenDivisor
open scoped BigOperators

/-- Actual completed divided difference (including the diagonal derivative)
from §6.15/6.159; written as the polynomial geometric sum so that no
division by the diagonal is introduced. -/
theorem divided_moment_interval1302 {m : ℕ} (t : Fin m→ℂ)
    (w : Fin m→Fin m→ℂ)
    (hw : ∀ a : Fin m, ∀ s h : ℕ, s<m → h≤a.val →
        (∑ i,t i^(s+h)*w a i)=if s+h=a.val then 1 else 0)
    (a : Fin m) (s u : ℕ) (hs:s<m) (hu:u-1≤a.val)
    (i : Fin m) :
    (∑ j,(∑ h ∈ Finset.range u,t i^(u-1-h)*t j^h)*t j^s*w a j) =
      if s≤a.val ∧ a.val-s<u then t i^(u-1-(a.val-s)) else 0 := by
  classical
  calc
    _ = ∑ h ∈ Finset.range u,t i^(u-1-h)*(∑ j,t j^(s+h)*w a j) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    _ = ∑ h ∈ Finset.range u,t i^(u-1-h)*(if s+h=a.val then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [hw a s h hs (by have := Finset.mem_range.mp hh; omega)]
    _ = _ := by
      by_cases hc : s≤a.val ∧ a.val-s<u
      · rw [if_pos hc, Finset.sum_eq_single (a.val-s)]
        · simp [show s+(a.val-s)=a.val by omega]
        · intro h hh hn
          simp [show s+h≠a.val by omega]
        · intro hn
          exact (hn (Finset.mem_range.mpr hc.2)).elim
      · rw [if_neg hc]
        apply Finset.sum_eq_zero
        intro h hh
        have := Finset.mem_range.mp hh
        simp [show s+h≠a.val by omega]

#print axioms divided_moment_interval1302
end RectangularH3.EvenDivisor
