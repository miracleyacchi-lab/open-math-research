import Mathlib

/-! Arithmetic candidates for the three-axis grid construction.
    Not kernel checked in the research environment. -/
namespace FriedlandThreeAxisGrid

theorem exactBudget (u v t l q : ℤ)
    (h : u*q = (v-1)*(t-(u-1)*l)-(t-l)) :
    u*(1+t-l+q) + v*(1+(u-1)*l) + (t+1)*((u-1)*(v-1)+1)-2
      = u*v*(t+1) := by
  linear_combination h

theorem perfectFamily (k : ℤ) :
    (18*k+3)*(30*k+5)*(72*k+9) =
    (9*(6*k+1)^2)*((18*k+3)+(30*k+5)+(72*k+9)-2) := by
  ring

theorem strictCriticalFamily (k : ℤ) (hk : 1 ≤ k) :
    72*k+9 < (18*k+2)*(30*k+4) := by
  nlinarith [sq_nonneg k]

#print axioms exactBudget
#print axioms perfectFamily
#print axioms strictCriticalFamily
end FriedlandThreeAxisGrid
