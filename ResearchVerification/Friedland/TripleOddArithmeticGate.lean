import ResearchVerification.Friedland.TripleTwoRadialGate
import ResearchVerification.Friedland.SquareGroupedArithmetic

/-! Connect the exact triple rank budget to the existing analytic
odd-axis arithmetic. The external count is E=r0-m, not r0.
These lemmas discharge the two-equation numerical gate for the
far and near large odd regimes; they do not assert the remaining
grouped gluing or global anchor theorem. -/

namespace ResearchVerification.Friedland.TripleOddArithmeticGate

open TripleOwnConormal TripleDirectionCharts TripleMinrankOpen
open TripleLowRankCover MvPolynomial

theorem budget_eight (m : ℕ) (hm : 11 ≤ m) :
    budget m 8=18*m-82 := by
  unfold budget
  omega

theorem budget_ten (m : ℕ) (hm : 13 ≤ m) :
    budget m 10=22*m-122 := by
  unfold budget
  omega

/-- Convert the exact rational far-width inequalities into the
natural-number conditions of the actual two-radial gate. -/
theorem far_budget (a m r₀ : ℕ)
    (ha : 27 ≤ a) (hm : 2*a ≤ m)
    (hr : 2*(a:ℚ)*m/5-2*(m:ℚ)/3-3 ≤ r₀) :
    10 ≤ m ∧ 2*m-1 ≤ r₀-m ∧ budget m 8 ≤ 2*(r₀-m) := by
  have ha' : (27:ℚ) ≤ a := by exact_mod_cast ha
  have hm' : 2*(a:ℚ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₁,h₂⟩ := SquareGroupedArithmetic.odd_far_triple
    (a:ℚ) (m:ℚ) (r₀:ℚ) ha' hm' hr
  have h₁' : 3*m+2 ≤ r₀ := by exact_mod_cast h₁
  have hsub : m ≤ r₀ := by omega
  have hl : 82 ≤ 18*m := by omega
  have hcast : ((18*m-82 : ℕ):ℚ) ≤ ((2*(r₀-m) : ℕ):ℚ) := by
    push_cast [Nat.cast_sub hl,Nat.cast_sub hsub]
    exact h₂
  have h₂' : 18*m-82 ≤ 2*(r₀-m) := by exact_mod_cast hcast
  refine ⟨by omega,by omega,?_⟩
  rwa [budget_eight m (by omega)]

/-- The corresponding near-width gate at the exact a=39 threshold. -/
theorem near_budget (a m r₀ : ℕ)
    (ha : 39 ≤ a) (hm : a ≤ m)
    (hr : (a:ℚ)*m/3-(m:ℚ)/2-4 ≤ r₀) :
    12 ≤ m ∧ 2*m-1 ≤ r₀-m ∧ budget m 10 ≤ 2*(r₀-m) := by
  have ha' : (39:ℚ) ≤ a := by exact_mod_cast ha
  have hm' : (a:ℚ) ≤ m := by exact_mod_cast hm
  obtain ⟨h₁,h₂⟩ := SquareGroupedArithmetic.odd_near_triple
    (a:ℚ) (m:ℚ) (r₀:ℚ) ha' hm' hr
  have h₁' : 3*m+2 ≤ r₀ := by exact_mod_cast h₁
  have hsub : m ≤ r₀ := by omega
  have hl : 122 ≤ 22*m := by omega
  have hcast : ((22*m-122 : ℕ):ℚ) ≤ ((2*(r₀-m) : ℕ):ℚ) := by
    push_cast [Nat.cast_sub hl,Nat.cast_sub hsub]
    exact h₂
  have h₂' : 22*m-122 ≤ 2*(r₀-m) := by exact_mod_cast hcast
  refine ⟨by omega,by omega,?_⟩
  rwa [budget_ten m (by omega)]

/-- In the far analytic regime all nonzero actual contractions have
rank >=9 on a common nonempty open of external tuples. -/
theorem far_rank_open (a m r₀ : ℕ) (ha : 27 ≤ a) (hm : 2*a ≤ m)
    (hr : 2*(a:ℚ)*m/5-2*(m:ℚ)/3-3 ≤ r₀)
    (s t : Fin m → ℂ) (hg : TripleUnmarkedCharts.Good s t) :
    ∃ Q : MvPolynomial (Points m (r₀-m)) ℂ,Q ≠ 0 ∧
      ∀ v : Points m (r₀-m) → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → 8 < (contraction F x).rank := by
  obtain ⟨h₁,h₂,h₃⟩ := far_budget a m r₀ ha hm hr
  exact TripleTwoRadialGate.rank_open s t hg (by omega) (by omega) h₂ h₃

/-- In the near analytic regime the analogous threshold is 11. -/
theorem near_rank_open (a m r₀ : ℕ) (ha : 39 ≤ a) (hm : a ≤ m)
    (hr : (a:ℚ)*m/3-(m:ℚ)/2-4 ≤ r₀)
    (s t : Fin m → ℂ) (hg : TripleUnmarkedCharts.Good s t) :
    ∃ Q : MvPolynomial (Points m (r₀-m)) ℂ,Q ≠ 0 ∧
      ∀ v : Points m (r₀-m) → ℂ,eval v Q ≠ 0 →
        ∀ F : Tensor (Fin m),Conditions s t F → Radial v F → F ≠ 0 →
          ∀ x : Vec,x ≠ 0 → 10 < (contraction F x).rank := by
  obtain ⟨h₁,h₂,h₃⟩ := near_budget a m r₀ ha hm hr
  exact TripleTwoRadialGate.rank_open s t hg (by omega) (by omega) h₂ h₃

#print axioms far_budget
#print axioms near_budget
#print axioms far_rank_open
#print axioms near_rank_open

end ResearchVerification.Friedland.TripleOddArithmeticGate
