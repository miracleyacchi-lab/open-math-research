import Mathlib

namespace ResearchVerification.Friedland

/-- Lower weights available after pre-filling unit-only bins. -/
theorem mixedWeight_lowBudget (a k1 k2 j : ℤ)
    (hk : 2*(k1+k2) ≤ a) (h1 : 0 ≤ k1) (hj : 0 ≤ j) :
    5*(a-j) ≤ 6*a-k1-2*k2-j := by
  linarith

/-- Remaining threes can be placed singly using the remaining units. -/
theorem mixedWeight_threeBudget (a k1 k2 j m : ℤ)
    (hk : 2*(k1+k2) ≤ a) (h2 : 0 ≤ k2)
    (h : 2*(a-k2)+(a-k1-j)+3*m ≤ 4*(a-j)) :
    m ≤ a-k1-j := by
  linarith

/-- Each pair of unit quotas leaves two zero-capacity bins. -/
theorem mixedWeight_unitBins (a k1 j : ℤ)
    (hk : 0 ≤ k1) (h : j+2*k1 ≤ a) : j ≤ a-k1 := by
  linarith

/-- Arithmetic only: the example family is perfect. -/
theorem mixedWeight_familyPerfect (d : ℤ) :
    let A := 3*d^2-5*d-9
    let a := 2*A
    let b := 4*d+2
    let c := 2*d^2-2*d-6
    let r := A*(2*d+1)
    r*(a+b+c-2)=a*b*c := by
  dsimp
  ring

/-- Arithmetic only: the two exact directed quotas. -/
theorem mixedWeight_familyQuotas (d : ℤ) :
    let b := 4*d+2
    let c := 2*d^2-2*d-6
    let r := (3*d^2-5*d-9)*(2*d+1)
    b*c-r-d*(b+c-2)+d*(d-1)=2*d^2-3 ∧
      b*c-r-(d+1)*(b+c-2)+d*(d+1)=3 := by
  dsimp
  constructor <;> ring

#print axioms mixedWeight_lowBudget
#print axioms mixedWeight_threeBudget
#print axioms mixedWeight_unitBins
#print axioms mixedWeight_familyPerfect
#print axioms mixedWeight_familyQuotas

end ResearchVerification.Friedland
