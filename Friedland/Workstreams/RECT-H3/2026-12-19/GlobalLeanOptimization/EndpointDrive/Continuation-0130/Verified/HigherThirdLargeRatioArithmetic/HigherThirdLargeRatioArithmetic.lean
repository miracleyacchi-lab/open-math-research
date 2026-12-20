import CorrectedNormalized

namespace RectangularH3.LowDeficit

/-- Uniform k=7 scalar bound extending HIGHER §4 to widths b≥130 when
a>b/4 and Q≥5/4. Critical lower endpoint is used with its strict sign. -/
theorem higher_third_large_ratio_scalar (a b E c : ℚ)
    (ha : 33 ≤ a) (hb : 130 ≤ b) (_he : 0 < E) (hE : E ≤ 3*b)
    (hQlo : 5*(a+b-2) ≤ 4*E)
    (hc : (a*b-E-1)*(a+b-2) < c*(E+1)) :
    let L := a+b-2
    let Q := E/L
    let u := Q-1
    let U := L/(c-L)
    max (Q^2/u) (max (Q+(1+U)/u) (1+u*(1+U)+1/u)) <
      7*(b-12)/(b-6) := by
  dsimp only
  set L := a+b-2 with hLdef
  have hL : 0<L := by linarith
  have hc9 : 9*L < c := by
    have hab : 0 ≤ (a-33)*b := mul_nonneg (by linarith) (by linarith)
    have H := mul_lt_mul_of_pos_right (show 9*(E+1)<a*b-E-1 by linarith) hL
    have hp : 9*L*(E+1) < c*(E+1) := by nlinarith only [H,hc]
    exact lt_of_mul_lt_mul_right hp (by linarith)
  set Q := E/L with hQ
  set u := Q-1 with hu
  set U := L/(c-L) with hU
  have hU8 : U ≤ 1/8 := (div_le_iff₀ (by linarith : 0<c-L)).2 (by linarith)
  have hQ0 : 5/4 ≤ Q := (le_div_iff₀ hL).2 (by linarith)
  have hQ1 : Q ≤ 3 := (div_le_iff₀ hL).2 (by linarith)
  have hu0 : 1/4 ≤ u := by linarith
  have hu1 : u ≤ 2 := by linarith
  have hu_pos : 0<u := by linarith
  have hpar : 0 ≤ (u-1/4)*(2-u) := mul_nonneg (by linarith) (by linarith)
  have hprod : u*U ≤ u*(1/8) := mul_le_mul_of_nonneg_left hU8 hu_pos.le
  have hη : (13:ℚ)/2 ≤ 7*(b-12)/(b-6) :=
    (le_div_iff₀ (by linarith : 0<b-6)).2 (by linarith)
  have hc1 : Q^2/u ≤ 25/4 := by
    apply (div_le_iff₀ hu_pos).2
    rw [show Q=u+1 by linarith only [hu]]
    nlinarith only [hpar, hu0]
  have hc2 : Q+(1+U)/u ≤ 25/4 := by
    have H : (1+U)/u ≤ 25/4-Q := by
      apply (div_le_iff₀ hu_pos).2
      rw [show Q=u+1 by linarith only [hu]]
      nlinarith only [hpar, hu0, hU8]
    linarith
  have hc3 : 1+u*(1+U)+1/u ≤ 25/4 := by
    have H : 1/u ≤ 25/4-(1+(9/8)*u) := by
      apply (div_le_iff₀ hu_pos).2
      nlinarith only [hpar, hu0]
    nlinarith only [H,hprod]
  exact max_lt_iff.mpr ⟨by linarith,max_lt_iff.mpr ⟨by linarith,by linarith⟩⟩

theorem higher_third_large_ratio_reserve (a b E : ℕ)
    (ha : 33 ≤ a) (hb : 130 ≤ b) (he : 2*b < E) (hE : E ≤ 3*b) :
    let B := b-7
    let h := (E+B-1)/B
    let p := max 7 (h+(h-1)*(7-h))
    let T := B/h
    (h=3 ∨ h=4) ∧ p≤13 ∧ p<a ∧ 7≤T ∧ (a-1)*7≤(a-p)*T := by
  dsimp only
  set B := b-7 with hB
  have hBpos : 0<B := by omega
  have hhlo : 3 ≤ (E+B-1)/B := (Nat.le_div_iff_mul_le hBpos).2 (by omega)
  have hhhi : (E+B-1)/B < 5 := (Nat.div_lt_iff_lt_mul hBpos).2 (by omega)
  set h := (E+B-1)/B
  have hg : h=3 ∨ h=4 := by omega
  have hp : max 7 (h+(h-1)*(7-h)) ≤ 13 := by
    rcases hg with h3|h4
    · rw [h3]; decide
    · rw [h4]; decide
  have hT : 30≤B/h := (Nat.le_div_iff_mul_le (by omega : 0<h)).2 (by omega)
  have hpT := Nat.mul_le_mul_left (a-max 7 (h+(h-1)*(7-h))) hT
  exact ⟨hg,hp,by omega,by omega,by omega⟩

#print axioms higher_third_large_ratio_scalar
#print axioms higher_third_large_ratio_reserve
end RectangularH3.LowDeficit
