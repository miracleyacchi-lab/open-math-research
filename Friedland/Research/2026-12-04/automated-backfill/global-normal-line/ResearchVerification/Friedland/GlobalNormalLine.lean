import Mathlib

namespace ResearchVerification

/-- Gale dimension calculation when each projected matrix tangent is a hyperplane.
    This is only the arithmetic part of the geometric proof. -/
theorem galeHyperplaneBudget (r c h : ℤ) :
    r*h - ((r-c)*(h+1) - min r ((r-c)*(h+1))) =
      min (r*h) (c*(h+1)) := by
  by_cases hh : r ≤ (r-c)*(h+1)
  · have hb : c*(h+1) ≤ r*h := by nlinarith only [hh]
    rw [min_eq_left hh, min_eq_right hb]
    ring
  · have hh' : (r-c)*(h+1) ≤ r := le_of_not_ge hh
    have hb : r*h ≤ c*(h+1) := by nlinarith only [hh']
    rw [min_eq_right hh', min_eq_left hb]
    ring

/-- Exact inequalities for the expected-rank plateau r = mn. -/
theorem normalLinePlateau (m n c : ℤ) :
    ((m*n-1)*(m+n+c) < (m+1)*(n+1)*c ∧
      (m+1)*(n+1)*c ≤ m*n*(m+n+c)) ↔
    ((m*n-1)*(m+n) < c*(m+n+2) ∧
      c*(m+n+1) ≤ m*n*(m+n)) := by
  constructor <;> intro hh <;> constructor
  · nlinarith only [hh.1]
  · nlinarith only [hh.2]
  · nlinarith only [hh.1]
  · nlinarith only [hh.2]

/-- A linear functional separating each vector within its group recovers every
    coefficient of a vanishing grouped linear combination. This is the
    independence step in the Gale basis allocation. -/
theorem galeGroupedCoefficientZero
    {ι κ V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V]
    (g : ι → κ) (v : ι → V) (x : ι → ℂ)
    (recover : ∀ j : ι, ∃ f : V →ₗ[ℂ] ℂ,
      ∀ i : ι, g i = g j → f (v i) = if i = j then 1 else 0)
    (hz : ∀ k : κ, (∑ i : ι, if g i = k then x i • v i else 0) = 0) :
    ∀ j : ι, x j = 0 := by
  classical
  intro j
  obtain ⟨f, hf⟩ := recover j
  have heq := congrArg (fun z : V => f z) (hz (g j))
  have hs : (∑ i : ι, if g i = g j then x i * f (v i) else 0) = 0 := by
    simpa only [map_sum, apply_ite, map_smul, map_zero, smul_eq_mul] using heq
  have ht : (∑ i : ι, if g i = g j then x i * f (v i) else 0) = x j := by
    rw [Finset.sum_eq_single j]
    · simp [hf j rfl]
    · intro i _ hij
      by_cases hg : g i = g j
      · simp [hg, hf i hg, hij]
      · simp [hg]
    · simp
  exact ht.symm.trans hs

end ResearchVerification

#print axioms ResearchVerification.galeHyperplaneBudget
#print axioms ResearchVerification.normalLinePlateau
#print axioms ResearchVerification.galeGroupedCoefficientZero
