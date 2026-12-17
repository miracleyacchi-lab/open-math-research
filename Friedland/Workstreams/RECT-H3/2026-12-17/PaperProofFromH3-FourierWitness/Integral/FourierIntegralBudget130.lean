import FourierIntegralBatch130

namespace RectangularH3.FortyEight.Mixed.Integral130

/-- At the zero remainder, the original batch budget pays for an actual
complementary rectangle for *all* physical radial labels. -/
theorem integral_budget_iff130 {a b c r q : ℕ}
    (hc : 0<c) (hq : q≤a) (hr : r≤a*b) :
    (q*c)*b ≤ c*(a*b-r) ↔ r≤(a-q)*b := by
  have hs : (a-q)*b+q*b=a*b := by rw [← Nat.add_mul,Nat.sub_add_cancel hq]
  have hm : (q*c)*b=c*(q*b) := by ring
  rw [hm]
  constructor
  · intro h
    have h' := Nat.le_of_mul_le_mul_left h hc
    omega
  · intro h
    apply Nat.mul_le_mul_left
    omega

/-- Exact s=0 geometry under the stationary manuscript's input budget. -/
theorem integral_coded_witness_of_budget130 {a b c r q : ℕ}
    (sel : Fin c × Fin q ↪ Fin r) (d : Fin b) (hc : 0<c) (hq : q≤a)
    (hr : r≤a*b) (hbudget : (q*c)*b ≤ c*(a*b-r)) :
    ∃ z : Marks r a b c → ℂ,
      (∀ t, yAt (integralMarks sel z) t d ≠ 0) ∧
      LinearIndependent ℂ (literalIntegral sel d z) :=
  integral_coded_augmented_witness130 sel d hq
    ((integral_budget_iff130 hc hq hr).mp hbudget)

#print axioms integral_budget_iff130
#print axioms integral_coded_witness_of_budget130
end RectangularH3.FortyEight.Mixed.Integral130
