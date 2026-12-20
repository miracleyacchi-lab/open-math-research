import HigherFiniteIntervalChecker

namespace RectangularH3.LowDeficit

/-- Domain complementary to the three uniformly certified t=0 branches
inside the late smallDeficit catalog. This is not a GridSpan residual. -/
theorem higher_catalog_arith_complement {a b E : ℕ} :
    ¬ (4*a≤b ∨ (130≤b ∧ 4*a>b ∧ 5*(a+b-2)≤4*E) ∨
      (203≤b ∧ 4*E<5*(a+b-2))) ↔
    (4*a>b ∧ b<130 ∧ 5*(a+b-2)≤4*E) ∨
      (4*a>b ∧ b<203 ∧ 4*E<5*(a+b-2)) := by omega

/-- A high-ratio representative below the uniform width cutoff, at the
minimum and maximum c of the same strict rank interval. -/
theorem higher_catalog_high_ratio_example :
    higherFiniteActive 40 100 230 = true ∧
    higherFiniteLo 40 100 230 = 2252 ∧ higherFiniteHi 40 100 230 = 2262 ∧
    higherCandidate 40 100 230 2252 5 0 ∧ higherCandidate 40 100 230 2262 5 0 := by
  decide +kernel

/-- A low-ratio representative below the uniform width cutoff. The
original finite witness k=12 need not equal the uniform sqrt selector. -/
theorem higher_catalog_sqrt_example :
    higherFiniteActive 100 100 220 = true ∧
    higherFiniteLo 100 100 220 = 8762 ∧ higherFiniteHi 100 100 220 = 8802 ∧
    higherCandidate 100 100 220 8762 12 0 ∧ higherCandidate 100 100 220 8802 12 0 := by
  decide +kernel

#print axioms higher_catalog_arith_complement
#print axioms higher_catalog_high_ratio_example
#print axioms higher_catalog_sqrt_example
end RectangularH3.LowDeficit
