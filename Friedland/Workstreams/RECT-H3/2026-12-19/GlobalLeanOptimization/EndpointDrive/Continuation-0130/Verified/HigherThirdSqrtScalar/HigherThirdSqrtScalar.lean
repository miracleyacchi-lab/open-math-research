import CorrectedNormalized

namespace RectangularH3.LowDeficit

/-- Original ordinary small charges; the large-contact trigger is false. -/
theorem higher_third_sqrt_scalar
    (a b E c k : ℚ) (hb : 65≤b) (hab : a≤b) (hE : 2*b<E)
    (hQ : 4*E<5*(a+b-2))
    (hc : (a*b-E-1)*(a+b-2)<c*(E+1))
    (hk : 4*b≤k^2) (hk10 : 10≤k)
    (hf : a+b-2 < (E-(a+b-2))^2 - 2*(E-(a+b-2))) :
    let L := a+b-2
    let f := E-L
    let Q := E/L
    let u := f/L
    let U := L/(c-L)
    Q^2/u < k ∧ Q+(1+U)/u < k ∧ 1+u*(1+U)+1/u < k ∧ E≤2*(L-1) := by
  dsimp only
  set L := a+b-2
  set f := E-L
  have hL : 0<L := by linarith
  have hf0 : 0<f := by linarith
  have ha : 39≤a := by linarith
  have hcb : 11*L<c := by
    have H : 0≤(a-39)*b := mul_nonneg (by linarith) (by linarith)
    have H₁ : 11*(E+1)<a*b-E-1 := by nlinarith only [H,hQ,hab,hb]
    have H₂ := mul_lt_mul_of_pos_right H₁ hL
    have H₃ : 11*L*(E+1)<c*(E+1) := by nlinarith only [H₂,hc]
    exact lt_of_mul_lt_mul_right H₃ (by linarith)
  set Q := E/L
  set u := f/L
  set U := L/(c-L)
  have hu0 : 0<u := div_pos hf0 hL
  have hu1 : u<1/4 := (div_lt_iff₀ hL).2 (by linarith)
  have hU : U≤1/10 := (div_le_iff₀ (by linarith : 0<c-L)).2 (by linarith)
  have hqu : Q=u+1 := by
    calc
      E/L = (f+L)/L := by congr 1; linarith
      _ = f/L+1 := by rw [add_div,div_self hL.ne']
  have hInv : 1/u ≤ 3*k/4 := by
    have hF : L < f^2 := by linarith
    have hA : 0 ≤ L/f := (div_pos hL hf0).le
    have hB : (L/f)^2 < L := by
      have H := mul_lt_mul_of_pos_left hF hL
      calc
        _ = L^2 / f^2 := by rw [div_pow]
        _ < L := (div_lt_iff₀ (pow_pos hf0 2)).2 (by nlinarith only [H])
    have hh : (L/f)^2 < (3*k/4)^2 := by nlinarith only [hB,hk,hab,hb]
    have hInv' : L/f ≤ 3*k/4 := by
      by_contra! H
      nlinarith only [mul_pos (sub_pos.mpr H) (show 0<L/f+3*k/4 by linarith),hh]
    simpa [u,one_div,inv_div] using hInv'
  have h₁ : Q^2/u = u+2+1/u := by
    rw [hqu]
    field_simp [hu0.ne']
    ring
  have h₂ : (1+U)/u ≤ (11/10)*(1/u) := by
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (show 1+U≤11/10 by linarith) (inv_nonneg.mpr hu0.le)
  have h₃ : u*(1+U) ≤ (1/4)*(11/10) := calc
    _ ≤ u*(11/10) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hu1.le (by norm_num)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms higher_third_sqrt_scalar
end RectangularH3.LowDeficit
