import Mathlib

/- Uncompiled, report-only arithmetic helpers. Not an official-target proof. -/
namespace ResearchVerification.IndependentBlockDraft

/-- Algebraic multiplication of the two-track affine endpoint. -/
theorem affineEndpoint (C q r H J L b : ℤ) :
    C * (H*L*q-(L*b+1)) * (J*r-1) =
      C*H*L*J*q*r-C*H*L*q-C*J*r*(L*b+1)+C*(L*b+1) := by
  ring

/-- Exact expression for the singleton cut. -/
theorem singletonCut (C P d H f ds : ℤ) (h : ds=H*d-C*P) :
    P*f+ds=H*d+P*(f-C) := by
  rw [h]
  ring

/-- Divisibility form of the full independent-cut congruence, with endpoint
    and initial residue witnesses provided. -/
theorem multiplyCut (A C f d M u v s : ℤ)
    (hf : f=s*C+M*u) (hd : A*C=d+M*v) :
    M ∣ A*f-s*d := by
  refine ⟨A*u+s*v, ?_⟩
  calc
    A*f-s*d = A*(s*C+M*u)-s*d := by rw [hf]
    _ = s*(A*C-d)+M*(A*u) := by ring
    _ = M*(A*u+s*v) := by rw [hd]; ring

/-- The numerical bound used in the large-cofactor branch. -/
theorem cofactorBound (d f A : ℝ) (hd : 1 ≤ d) (hf : 1 ≤ f)
    (hA : 0 ≤ A) (h : A < 4*d^3) :
    d*A*(A*f+d) < 20*d^7*f := by
  have hd0 : 0 < d := by linarith
  have hf0 : 0 < f := by linarith
  have h0 : 0 < A*f+d := by positivity
  have h1 : d*A < d*(4*d^3) := mul_lt_mul_of_pos_left h hd0
  have h2 : A*f+d ≤ 4*d^3*f+d := by
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_of_lt h) (le_of_lt hf0)) d
  have h3 : d*(4*d^3)*(A*f+d) ≤ d*(4*d^3)*(4*d^3*f+d) := by
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : d^5 ≤ d^7*f := by
    have h5 : 1 ≤ d^2 := by nlinarith
    have h6 : 1 ≤ d^2*f := by nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr hf)]
    calc
      d^5 = d^5*1 := by ring
      _ ≤ d^5*(d^2*f) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = d^7*f := by ring
  calc
    d*A*(A*f+d) < d*(4*d^3)*(A*f+d) := mul_lt_mul_of_pos_right h1 h0
    _ ≤ d*(4*d^3)*(4*d^3*f+d) := h3
    _ = 16*d^7*f+4*d^5 := by ring
    _ ≤ 20*d^7*f := by linarith

end ResearchVerification.IndependentBlockDraft
