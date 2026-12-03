import Mathlib

namespace ResearchVerification

/-- A surjective correction on the restriction kernel permits a lift with
zero prefix output, without changing the restriction. -/
theorem restrictionCarryLift {K V S E : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
    [AddCommGroup E] [Module K E] (R : V →ₗ[K] S) (Q : V →ₗ[K] E)
    (hR : Function.Surjective R)
    (hQ : ∀ e : E, ∃ v : V, R v = 0 ∧ Q v = e) (s : S) :
    ∃ v : V, R v = s ∧ Q v = 0 := by
  obtain ⟨v, hv⟩ := hR s
  obtain ⟨w, hw, hqw⟩ := hQ (Q v)
  refine ⟨v - w, ?_, ?_⟩
  · simp [hv, hw]
  · simp [hqw]

/-- The last pure restriction map kills the kernel left by the mixed map. -/
theorem restrictionCarryFinalKernel {K V S Z : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
    [AddCommGroup Z] [Module K Z] (R : V →ₗ[K] S) (F G : V →ₗ[K] Z)
    (hF : ∀ v, F v = 0 → R v = 0)
    (hG : ∀ v, R v = 0 → G v = 0 → v = 0)
    (v : V) (lam : K) (hmix : G v + lam • F v = 0) (hf : F v = 0) : v = 0 := by
  apply hG v (hF v hf)
  simpa [hf] using hmix

/-- Exact integer budget of peeling s first-axis dimensions. -/
theorem restrictionCarryBudget (a s t p b h : ℤ) :
    p * (h + s * (t - 1)) + ((a + s) * t - p) * (b - p) -
      (p * h + (a * t - p) * (b - p)) = s * (t * b - p) := by
  ring

/-- For the illustrative family, the perfect dimension identity follows
from its defining relations. -/
theorem restrictionCarryPerfect (a b c p t L g : ℤ)
    (hb : b = p * L) (hc : c = (a * t - p) * L - a + 2)
    (hg : t * g = c) :
    a * b * c = p * g * (a + b + c - 2) := by
  calc
    a * b * c = a * b * (t * g) := by rw [hg]
    _ = p * g * (a + b + c - 2) := by rw [hb, hc]; ring

end ResearchVerification

#print axioms ResearchVerification.restrictionCarryLift
#print axioms ResearchVerification.restrictionCarryFinalKernel
#print axioms ResearchVerification.restrictionCarryBudget
#print axioms ResearchVerification.restrictionCarryPerfect
