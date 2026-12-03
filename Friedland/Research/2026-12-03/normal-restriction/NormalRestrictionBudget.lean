import Mathlib

namespace ResearchVerification

/-- The restricted first-factor evaluations and the quotient account for all normal variables. -/
theorem normalRestrictionBudget (a b t p s h d : ℤ)
    (hh : h = (a-1)*(t-1)+1-p) (hd : d = a*t-p) :
    p*h+d*(b-p) = s*(b*t-p) + p*((a-s-1)*(t-1)+1-p) +
      ((a-s)*t-p)*(b-p) := by
  rw [hh, hd]
  ring

/-- Two separately rounded positive-denominator budgets cost at most one extra point. -/
theorem normalRestrictionCeilLoss (t D₁ D₂ c₁ c₂ c : ℤ)
    (ht : 0 < t)
    (h₁ : (c₁-1)*t < D₁) (h₂ : D₁ ≤ c₁*t)
    (h₃ : (c₂-1)*t < D₂) (h₄ : D₂ ≤ c₂*t)
    (h₅ : (c-1)*t < D₁+D₂) (h₆ : D₁+D₂ ≤ c*t) :
    c ≤ c₁+c₂ ∧ c₁+c₂ ≤ c+1 := by
  constructor
  · by_contra! h
    have hm : (c₁+c₂)*t ≤ (c-1)*t :=
      mul_le_mul_of_nonneg_right (by omega) ht.le
    nlinarith only [hm, h₂, h₄, h₅]
  · by_contra! h
    have hm : c*t ≤ (c₁+c₂-2)*t :=
      mul_le_mul_of_nonneg_right (by omega) ht.le
    nlinarith only [hm, h₁, h₃, h₆]

/-- The last incomplete group of hyperplane labels has dimension t-m. -/
theorem normalHyperplaneGroupBudget (p t k m : ℤ) (hp : p = k*t+m) :
    p*(t-1) = (p-k-1)*t+(t-m) := by
  rw [hp]
  ring

/-- Perfect parameter count for the two-parameter hyperplane-band family. -/
theorem normalHyperplaneFamilyPerfect (a k b : ℤ)
    (hb : 3*b = ((a-2)*(a-1)+1)*(2+a*k)) :
    let p := (a-2)*(a-1)+1
    let L := 1+k*(a-1)
    let c := a*L
    let r := p*L
    r*(a+b+c-2) = a*b*c := by
  dsimp
  linear_combination -((a-1)*(1+k*(a-1))) * hb

end ResearchVerification
