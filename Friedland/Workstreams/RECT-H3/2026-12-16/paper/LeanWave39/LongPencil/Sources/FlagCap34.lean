import SharpMixed33

/-! Numerical contradiction for a saturated flag. This module makes no
    existence assertion: the geometry will supply the three ranks,
    the flag inequality and the clipped cost. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {t c E r M H D w K Q d : ℕ}

theorem reduce_flag34
    (hc : c = t+Q) (hE : H+D = E) (hm : M+w=t) (hk : d+K=M) (hw : w ≤ D)
    (hsl : r*t < E*c+t+c) (hf : c*H + d*(D-w) < r*M+H*w) :
    r*w < t+c+E*w+t*w+D*(Q+K) := by
  have h₁ := Nat.add_lt_add_right hf (d*w)
  rw [Nat.add_assoc,← Nat.mul_add,Nat.sub_add_cancel hw] at h₁
  have h₂ : c*E = c*H+c*D := by rw [← Nat.mul_add,hE]
  have h₃ : d*D+Q*D+K*D+w*D = c*D := by
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,show d+Q+K+w=c by omega]
  have h₄ : r*M+r*w = r*t := by rw [← Nat.mul_add,hm]
  have h₅ : H*w+w*D=E*w := by rw [Nat.mul_comm w D,← Nat.add_mul,hE]
  have h₆ := Nat.mul_le_mul_right w (show d ≤ t by omega)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hsl]

theorem scale_flag34
    (ht : 0 < t) (hc : c = t+Q) (hq : 2*t ≤ Q)
    (hw : 2 ≤ w) (hK : 5*t ≤ K*K)
    (he : K*t ≤ E+K*K+t) (hD : D ≤ w*K)
    (hcrit : E*c ≤ r*t) (h : r*w < t+c+E*w+t*w+D*(Q+K)) :
    w*K*t < D*t + 2*w*(K*K) := by
  have h₁ : w*E*Q < (t+c)*t + w*t*t + D*Q*t + D*K*t := by
    have h₀ := Nat.mul_le_mul_left w hcrit
    have h' := Nat.mul_lt_mul_of_pos_right h ht
    rw [hc] at h₀ h' ⊢
    linarith only [h₀,h']
  have h₂ := Nat.mul_le_mul_left (w*Q) he
  have h₃ := Nat.mul_le_mul_right t (show t+c ≤ w*Q by
    have := Nat.mul_le_mul_right Q hw;omega)
  have h₄ := Nat.mul_le_mul_right (w*t) hq
  have h₅ := Nat.mul_le_mul hD (Nat.mul_le_mul_left K hq)
  have h₆ := Nat.mul_le_mul_left (w*Q) hK
  suffices hlt : Q*(w*K*t) < Q*(D*t+2*w*(K*K)) from Nat.lt_of_mul_lt_mul_left hlt
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem clip_squeeze34 (hK : 5 ≤ K) (hk : 4*K ≤ t) (hw : 5*w ≤ t)
    (htri : 2*D ≤ w*(w+1)) (hclip : K ≤ w → 2*D+K*K ≤ 2*K*w+K) :
    D ≤ w*K ∧ D*t + 2*w*(K*K) ≤ w*K*t := by
  by_cases h : K ≤ w
  · have h₁ := hclip h
    have h₂ := Nat.mul_le_mul_left K hK
    have h₃ := Nat.mul_le_mul_right t h₁
    have h₄ := Nat.mul_le_mul_right t h₂
    have h₅ := Nat.mul_le_mul_right (K*K) hw
    constructor
    · linarith only [h₁,h₂,hK]
    · linarith only [h₃,h₄,h₅]
  · have h₁ := htri.trans (Nat.mul_le_mul_left w (show w+1 ≤ K by omega))
    have h₂ := Nat.mul_le_mul_right t h₁
    have h₃ := Nat.mul_le_mul_left (w*K) hk
    exact ⟨by omega,by linarith only [h₂,h₃]⟩

theorem large_flag_impossible34
    (ht : 0 < t) (hc : 3*t ≤ c) (hE : H+D = E) (hm : M+w=t) (hm' : K ≤ M)
    (hw : 2 ≤ w) (hw' : w ≤ D) (hwidth : 5*w ≤ t)
    (hk : 5 ≤ K) (hk' : 4*K ≤ t) (hK : 5*t ≤ K*K)
    (he : K*t ≤ E+K*K+t) (hcrit : E*c ≤ r*t)
    (hsl : r*t < E*c+t+c) (hf : c*H + (M-K)*(D-w) < r*M+H*w)
    (htri : 2*D ≤ w*(w+1)) (hclip : K ≤ w → 2*D+K*K ≤ 2*K*w+K) : False := by
  obtain ⟨hD,hs⟩ := clip_squeeze34 hk hk' hwidth htri hclip
  have hq : c=t+(c-t) := by omega
  have h := reduce_flag34 hq hE hm (Nat.sub_add_cancel hm') hw' hsl hf
  exact (Nat.not_lt_of_le hs) (scale_flag34 ht hq (by omega) hw hK he hD hcrit h)

#print axioms reduce_flag34
#print axioms scale_flag34
#print axioms clip_squeeze34
#print axioms large_flag_impossible34
end
end RectangularH3.FortyEight
