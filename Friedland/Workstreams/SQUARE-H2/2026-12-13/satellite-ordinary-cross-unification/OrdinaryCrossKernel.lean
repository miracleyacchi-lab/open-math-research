import Mathlib

/-! Elementary kernels for the symbolic ordinary satellite cross proof.
Isolated source candidate, not yet compiled. These are algebraic cores;
the actual cross-profile geometric integration remains separate. -/
namespace ResearchVerification.Friedland.SquareH2.OrdinaryCrossKernel

/-- The six residual scalar equations for S4 x U3. -/
theorem four_singleton_residual {K : Type*} [Field K] [CharZero K]
    (a b c d e f : K)
    (h1 : b-2*d=0) (h2 : -b-2*c=0) (h3 : a+2*d=0)
    (h4 : -2*b+d-2*f=0) (h5 : 2*b+c-2*e=0) (h6 : -d+2*e=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have hd : d=0 := by
    linear_combination (-(3/4:K))*h1 + (-(1/4:K))*h2 +
      (1/2:K)*h5 + (1/2:K)*h6
  have hb : b=0 := by linear_combination h1+2*hd
  have hc : c=0 := by linear_combination (-(1/2:K))*(h2+hb)
  have ha : a=0 := by linear_combination h3-2*hd
  have he : e=0 := by linear_combination (1/2:K)*(h6+hd)
  have hf : f=0 := by linear_combination (-(1/2:K))*(h4+2*hb-hd)
  exact ⟨ha,hb,hc,hd,he,hf⟩

/-- Integer-denominator-cleared 3x3 Cauchy kernel for G6 x U3.
The three rows are the reciprocals at s=0,1,2 and t=3,4,5,
scaled by 60,12,6 respectively. -/
theorem cauchy_three_residual {K : Type*} [Field K] [CharZero K]
    (a b c : K)
    (h0 : 20*a+15*b+12*c=0) (h1 : 6*a+4*b+3*c=0)
    (h2 : 6*a+3*b+2*c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hb : b+c=0 := by linear_combination h1-h2
  have hc : c=0 := by
    linear_combination (-(3:K))*h0+10*h1+5*hb
  have hB : b=0 := by linear_combination hb-hc
  have ha : a=0 := by
    linear_combination (1/6:K)*(h2-3*hB-2*hc)
  exact ⟨ha,hB,hc⟩

/-- A two-point Vandermonde evaluation kills the two remaining
entries of a singleton component. -/
theorem two_evaluations {K : Type*} [Field K]
    (p q x y : K) (hne : p≠q)
    (h1 : x+y=0) (h2 : p*x+q*y=0) : x=0 ∧ y=0 := by
  have h : (p-q)*x=0 := by linear_combination h2-q*h1
  have hx := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hy : y=0 := by linear_combination h1-hx
  exact ⟨hx,hy⟩

#print axioms four_singleton_residual
#print axioms cauchy_three_residual
#print axioms two_evaluations

end ResearchVerification.Friedland.SquareH2.OrdinaryCrossKernel
