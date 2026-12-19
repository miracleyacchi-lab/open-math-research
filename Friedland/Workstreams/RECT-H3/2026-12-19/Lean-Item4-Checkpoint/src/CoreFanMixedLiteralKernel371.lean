import CoreFanMixedPairRows376
import CoreFanMotionSeedPairs343

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

theorem mixed_pair_left371 {a b c r : ℕ}
    (m : Mark293 a b c r) (i : Fin r) (f : Fin a × Fin b → ℂ) (j : Fin a) :
    (fixedPairMatrix364 m i *ᵥ f) (.inl j) = ∑ k, m.y i k*f (j,k) := mixed_pair_left376 m i f j

theorem mixed_pair_right371 {a b c r : ℕ}
    (m : Mark293 a b c r) (i : Fin r) (f : Fin a × Fin b → ℂ) (k : Fin b) :
    (fixedPairMatrix364 m i *ᵥ f) (.inr k) = ∑ j, m.x i j*f (j,k) := mixed_pair_right376 m i f k

/-- The actual fixed-pair tests plus the old literal radials are precisely
the original literal Jacobian conormal equations, with all three arms. -/
theorem mixed_literal_kernel_iff371 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ) :
    literalJac293 m *ᵥ (fun p => T p.1 p.2)=0 ↔
      (∀ i, (fixedPairMatrix364 m i*T) *ᵥ m.z i=0) ∧
      (∀ i l, ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*T p l=0) := by
  constructor
  · intro h
    obtain ⟨hx,hy,hr⟩ := literal_seed_pair_tests343 m T h
    refine ⟨?_,hr⟩
    intro i
    rw [← Matrix.mulVec_mulVec]
    funext p
    cases p with
    | inl j =>
      rw [mixed_pair_left371]
      exact hx i j
    | inr k =>
      rw [mixed_pair_right371]
      exact hy i k
  · rintro ⟨h,hr⟩
    apply literal_kernel_of_descended_word318 m T (T*(Matrix.of m.z).transpose) rfl _ _ hr
    · intro i j
      have hi := congrFun (h i) (.inl j)
      rw [← Matrix.mulVec_mulVec,mixed_pair_left371] at hi
      exact hi
    · intro i k
      have hi := congrFun (h i) (.inr k)
      rw [← Matrix.mulVec_mulVec,mixed_pair_right371] at hi
      exact hi

#print axioms mixed_literal_kernel_iff371
end
end RectangularH3.FortyEight.SmallWide
