import CorrectedNormalized

namespace RectangularH3.LowDeficit

/-- The actual §4 charged scalar bounds at (k=5,t=0) also cover the
finite LOWDEFICIT slice (a≥13, a≤ b/4, b≥65).
Hypotheses are the critical lower endpoint, not rounded approximations. -/
theorem higher_third_narrow_first_scalar
    (a b E c : ℚ) (ha : 13 ≤ a) (hb : 65 ≤ b) (hab : 4*a ≤ b)
    (hlo : 2*b < E) (hhi : E ≤ 3*b)
    (hc : (a*b-E-1)*(a+b-2) < c*(E+1)) :
    let L := a+b-2
    let Q := E/L
    let u := Q-1
    let U := L/(c-L)
    let C₁ := Q^2/u
    let C₂ := Q+(1+U)/u
    let C₃ := 1+u*(1+U)+1/u
    let ηk := 5*(b-8)/(b-4)
    (C₁ < ηk) ∧
      (if Q < 2 then C₂ < ηk ∧ C₃ < ηk else
        Q+1+max U (1/u) < 5 ∧ E ≤ 6*(b-1) ∧
        ((a+2)/L)*(u^2-1) ≤ u/U-1) := by
  dsimp only
  set L := a+b-2 with hLdef
  have hL : 0 < L := by linarith
  have hc3 : 3*L < c := by
    have hmul : 0 ≤ (a-13)*b := mul_nonneg (by linarith) (by linarith)
    have hcomp : 3*(E+1) < a*b-E-1 := by linarith
    have H := mul_lt_mul_of_pos_right hcomp hL
    have : 3*L*(E+1) < c*(E+1) := by nlinarith only [H,hc]
    exact lt_of_mul_lt_mul_right this (by linarith)
  set Q := E/L with hQ
  set u := Q-1 with hu
  set U := L/(c-L) with hU
  have hU_pos : 0 < U := div_pos hL (by linarith)
  have hU_half : U ≤ 1/2 := (div_le_iff₀ (by linarith : 0<c-L)).2 (by linarith)
  have hQlo : 8/5 < Q := (lt_div_iff₀ hL).2 (by linarith)
  have hQhi : Q < 3 := (div_lt_iff₀ hL).2 (by linarith)
  have hup : 0<u := by linarith
  have hu3 : 3/5 ≤ u := by linarith
  have hu2 : u < 2 := by linarith
  have hη : (14:ℚ)/3 ≤ 5*(b-8)/(b-4) :=
    (le_div_iff₀ (by linarith : 0<b-4)).2 (by linarith)
  have hc₁ : Q^2/u ≤ 9/2 := by
    apply (div_le_iff₀ hup).2
    have : 0 ≤ (u-1/2)*(2-u) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [this, hu]
  refine ⟨by linarith,?_⟩
  split
  · rename_i hQ2
    have hC₂div : (1+U)/u ≤ (5:ℚ)/2 := (div_le_iff₀ hup).2 (by linarith)
    have hInv : 1/u ≤ (5:ℚ)/3 := (div_le_iff₀ hup).2 (by linarith)
    have hpr : u*(1+U) ≤ 3/2 := calc
      u*(1+U) ≤ 1*(1+U) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 3/2 := by linarith
    constructor <;> linarith
  · rename_i hQ2
    have hu1 : 1 ≤ u := by linarith [le_of_not_gt hQ2]
    have hInv : 1/u ≤ 1 := (div_le_iff₀ hup).2 (by linarith)
    have hmx : max U (1/u) ≤ 1 := max_le (by linarith) hInv
    have hlower : 2 ≤ u/U := (le_div_iff₀ hU_pos).2 (by linarith)
    have hw : (a+2)/L ≤ 1/3 := (div_le_iff₀ hL).2 (by linarith)
    have hx : 0 ≤ u^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (by linarith : 0 ≤ u+1)]
    have huSq : u^2-1 ≤ 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 2-u) (by linarith : 0 ≤ 2+u)]
    have hprod : ((a+2)/L)*(u^2-1) ≤ 1 := calc
      _ ≤ (1/3)*(u^2-1) := mul_le_mul_of_nonneg_right hw hx
      _ ≤ 1 := by linarith
    exact ⟨by linarith,by linarith, by linarith⟩

#print axioms higher_third_narrow_first_scalar
end RectangularH3.LowDeficit
