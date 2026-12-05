import Mathlib

namespace ResearchVerification.Friedland.OffsetCompression

/-- The elementary factorization behind the offset obstruction. The right
inverse is explicit; no choice of a basis is needed in this statement. -/
theorem factor_through_projection {𝕜 E H M : Type*} [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup H] [Module 𝕜 H]
    [AddCommGroup M] [Module 𝕜 M]
    (T : E →ₗ[𝕜] H) (R : H →ₗ[𝕜] E) (F : E →ₗ[𝕜] M)
    (hR : ∀ y, T (R y) = y) (hF : ∀ x, T x = 0 → F x = 0) :
    ∀ x, F x = (F.comp R) (T x) := by
  intro x
  have hz : T (x - R (T x)) = 0 := by rw [map_sub, hR, sub_self]
  have hf := hF (x - R (T x)) hz
  rw [map_sub] at hf
  exact sub_eq_zero.mp hf

/-- All full-vector arm equations can be lifted exactly when the old map
kills the images of relations among the projected new first factors. -/
theorem offset_lift_iff {𝕜 E A H M : Type*} [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup H] [Module 𝕜 H] [AddCommGroup M] [Module 𝕜 M]
    (T : E →ₗ[𝕜] H) (S : E →ₗ[𝕜] A) (R : H →ₗ[𝕜] E)
    (f : A →ₗ[𝕜] M) (hR : ∀ y, T (R y) = y) :
    (∃ G : H →ₗ[𝕜] M, ∀ x, G (T x) + f (S x) = 0) ↔
      (∀ x, T x = 0 → f (S x) = 0) := by
  constructor
  · rintro ⟨G, hG⟩ x hx
    simpa [hx] using hG x
  · intro hf
    refine ⟨-((f.comp S).comp R), ?_⟩
    intro x
    have h := factor_through_projection T R (f.comp S) hR hf x
    change f (S x) = f (S (R (T x))) at h
    change -(f (S (R (T x)))) + f (S x) = 0
    rw [h, neg_add_cancel]

private theorem deficit (x y : ℤ) : max 0 (x-y) = x-min x y := by
  by_cases h : x ≤ y
  · simp [min_eq_left h, max_eq_left (show x-y ≤ 0 by omega)]
  · simp [min_eq_right (show y ≤ x by omega), max_eq_right (show 0 ≤ x-y by omega)]

/-- Exact algebraic conversion of the dense normal formula into waste minus
ordinary local dimension surplus, before taking the positive part. -/
theorem dense_waste_identity (a D e s B C d : ℤ) (hd : d = D*e-s) :
    d*(a-s)-B*min D d-C*min e d =
      s*(D+e-2-d)+B*max 0 (D-d)+C*max 0 (e-d) -
        (D*(s+B)+e*(s+C)+(a-2)*s-a*D*e) := by
  rw [deficit D d, deficit e d, hd]
  ring

/-- A full dense cell at zero ordinary surplus must be exactly at the
Grassmann dominance boundary; all other terms of the waste are nonnegative. -/
theorem dense_perfect_forces_boundary (D e s B C d : ℤ)
    (hs : 0 < s) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : d ≤ D+e-2)
    (hw : s*(D+e-2-d)+B*max 0 (D-d)+C*max 0 (e-d) ≤ 0) :
    d = D+e-2 := by
  have h1 : 0 ≤ B*max 0 (D-d) := mul_nonneg hB (le_max_left _ _)
  have h2 : 0 ≤ C*max 0 (e-d) := mul_nonneg hC (le_max_left _ _)
  by_contra hne
  have hp : 0 < D+e-2-d := by omega
  have hp' : 0 < s*(D+e-2-d) := mul_pos hs hp
  linarith

/-- The mixed extension has insufficient offset capacity in the literal
missing-coordinate example, despite enough anchor equations. -/
theorem obstruction_budget (m : ℤ) (hm : 3 ≤ m) :
    2*m-2 < 2*m-1 ∧ 2*m-1 ≤ 2*(m*m-1) := by
  constructor
  · omega
  · nlinarith [sq_nonneg (m-1)]

#print axioms factor_through_projection
#print axioms offset_lift_iff
#print axioms dense_waste_identity
#print axioms dense_perfect_forces_boundary
#print axioms obstruction_budget

end ResearchVerification.Friedland.OffsetCompression
