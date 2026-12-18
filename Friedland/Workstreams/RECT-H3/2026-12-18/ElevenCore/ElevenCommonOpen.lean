import ElevenBlockAssembly

namespace RectangularH3.ElevenCore

/-- A nonzero product evaluated at a point forces each factor to be
nonzero at that very point. -/
theorem factors_nonzero_at
    {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : List R) (h : f p.prod ≠ 0) :
    ∀ q ∈ p, f q ≠ 0 := by
  induction p with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, map_mul] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro hz
      exact h (by rw [hz, zero_mul])
    · apply ih _ q hq
      intro hz
      exact h (by rw [hz, mul_zero])

/-- Finite common-open witness for polynomial conditions on affine
space over an infinite field. -/
theorem common_polynomial_point
    {K σ : Type*} [Field K] [Infinite K]
    (p : List (MvPolynomial σ K)) (hp : ∀ q ∈ p, q ≠ 0) :
    ∃ x : σ → K, ∀ q ∈ p, MvPolynomial.eval x q ≠ 0 := by
  classical
  have hn : p.prod ≠ 0 := simultaneous_polynomial_nonzero p hp
  have he : ∃ x : σ → K, MvPolynomial.eval x p.prod ≠ 0 := by
    by_contra h
    push_neg at h
    apply hn
    exact MvPolynomial.funext h
  obtain ⟨x,hx⟩ := he
  exact ⟨x, factors_nonzero_at (MvPolynomial.eval x) p hx⟩

#print axioms factors_nonzero_at
#print axioms common_polynomial_point

end RectangularH3.ElevenCore
