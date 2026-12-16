import FlagCap34

/-! Arithmetic for noncanonical steps with small but nonzero crossing
    deficit. The owner-payment and the high-contact estimates both
    retain inequality slack in a form suitable for exact integers. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {t c E r M H D w K Q d : ℕ}

theorem near_scale35
    (ht : 0 < t) (hc : c = t+Q) (hq : 2*t ≤ Q)
    (hw : 2 ≤ w) (hK : t ≤ 2*(K*K))
    (he : K*t ≤ E+2*(K*K)) (hD : D ≤ w*K)
    (hcrit : E*c ≤ r*t) (h : r*w < t+c+E*w+t*w+D*(Q+K)) :
    w*K*t < D*t + 6*w*(K*K) := by
  have h₁ : w*E*Q < (t+c)*t + w*t*t + D*Q*t + D*K*t := by
    have h₀ := Nat.mul_le_mul_left w hcrit
    have h' := Nat.mul_lt_mul_of_pos_right h ht
    rw [hc] at h₀ h' ⊢
    linarith only [h₀,h']
  have h₂ := Nat.mul_le_mul_left (w*Q) he
  have h₃ := Nat.mul_le_mul (show t+c ≤ w*Q by
    have := Nat.mul_le_mul_right Q hw;omega) hK
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left w hq) hK
  have h₅ := Nat.mul_le_mul hD (Nat.mul_le_mul_left K hq)
  suffices hlt : Q*(w*K*t) < Q*(D*t+6*w*(K*K)) from Nat.lt_of_mul_lt_mul_left hlt
  linarith only [h₁,h₂,h₃,h₄,h₅,Nat.zero_le (w*Q*(K*K))]

theorem near_squeeze35 (hK : 5 ≤ K) (hk : 12*K ≤ t) (hw : 15*w ≤ t)
    (htri : 2*D ≤ w*(w+1)) (hclip : K ≤ w → 2*D+K*K ≤ 2*K*w+K) :
    D ≤ w*K ∧ D*t + 6*w*(K*K) ≤ w*K*t := by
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

theorem near_impossible35
    (ht : 0 < t) (hc : 3*t ≤ c) (hE : H+D = E) (hm : M+w=t) (hm' : K ≤ M)
    (hw : 2 ≤ w) (hw' : w ≤ D) (hwidth : 15*w ≤ t)
    (hk : 5 ≤ K) (hk' : 12*K ≤ t) (hK : t ≤ 2*(K*K))
    (he : K*t ≤ E+2*(K*K)) (hcrit : E*c ≤ r*t)
    (hsl : r*t < E*c+t+c) (hf : c*H + (M-K)*(D-w) < r*M+H*w)
    (htri : 2*D ≤ w*(w+1)) (hclip : K ≤ w → 2*D+K*K ≤ 2*K*w+K) : False := by
  obtain ⟨hD,hs⟩ := near_squeeze35 hk hk' hwidth htri hclip
  have hq : c=t+(c-t) := by omega
  have h := reduce_flag34 hq hE hm (Nat.sub_add_cancel hm') hw' hsl hf
  exact (Nat.not_lt_of_le hs) (near_scale35 ht hq (by omega) hw hK he hD hcrit h)

theorem paid_impossible35 {B g n : ℕ}
    (hsum : w+M=t) (he : H+w ≤ E) (hc : t ≤ c)
    (hflag : c*H + M*(E-H-w) < r*M+H*w) (hlo : K*M ≤ H+B)
    (hgate : r+t+g ≤ K*(c-t)+E) (hpay : B*(c-t) ≤ n*g) (hn : n≤M) : False := by
  have h₁ : M*(E-H-w)+M*H+M*w=M*E := by
    rw [← Nat.mul_add,← Nat.mul_add,show E-H-w+H+w=E by omega]
  have h₂ : (c-t)*H+H*w+M*H=c*H := by
    rw [Nat.mul_comm H w,← Nat.add_mul,← Nat.add_mul,show c-t+w+M=c by omega]
  have h₃ := Nat.mul_le_mul_right M hgate
  have h₄ := Nat.mul_le_mul_left (c-t) hlo
  have h₅ := Nat.mul_le_mul_right M (show w ≤ t by omega)
  have h₆ := hpay.trans (Nat.mul_le_mul_right g hn)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hflag]

#print axioms near_scale35
#print axioms near_squeeze35
#print axioms near_impossible35
#print axioms paid_impossible35
end
end RectangularH3.FortyEight

/-! Sharp high contact arithmetic when the falling star charges
    lose two at each step, covering all aspect ratios. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {t c E r M H D w K Q d : ℕ}

theorem scale_flag35
    (ht : 0 < t) (hc : c = t+Q) (hq : 2*t ≤ Q)
    (hw : 2 ≤ w) (hK : 80*t ≤ K*K)
    (he : K*t ≤ E+K*K+t) (hD : D ≤ w*K)
    (hcrit : E*c ≤ r*t) (h : r*w < t+c+E*w+t*w+D*(Q+K)) :
    32*w*K*t < 32*D*t + 49*w*(K*K) := by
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
  suffices hlt : Q*(32*w*K*t) < Q*(32*D*t+49*w*(K*K)) from Nat.lt_of_mul_lt_mul_left hlt
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem cap_small35 {s : ℕ} (hK : 40 ≤ K) (hk : 4*K ≤ t)
    (hw : 2 ≤ w) (h : w+1 ≤ 2*K) (h₂ : 2*s ≤ w+1)
    (hs : D ≤ s*(w+1-s)) :
    32*D*t + 49*w*(K*K) ≤ 32*w*K*t := by
  have h₀ : 4*D ≤ (w+1)*(w+1) := by
    have h' : s*(w+1-s)+s*s=s*(w+1) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h₂
    rw [hu] at h' hs ⊢
    linarith only [hs,h',Nat.zero_le (u*u)]
  have h₁ : 2*D ≤ w*(K+1) := by
    have h' := Nat.mul_le_mul_right w h
    linarith only [h₀,h',hw]
  have h₃ := Nat.mul_le_mul_right t h₁
  have h₄ := Nat.mul_le_mul_right (w*K) hk
  have h₅ := Nat.mul_le_mul_left (w*t) hK
  linarith only [h₃,h₄,h₅,Nat.zero_le (w*t)]

theorem cap_big35 {s : ℕ} (hK : 40 ≤ K)
    (hw : 11*w ≤ 7*t) (h : 2*K ≤ w+1) (h₁ : s≤K) (hs : D ≤ s*(w+1-s)) :
    32*D*t + 49*w*(K*K) ≤ 32*w*K*t := by
  have h₀ : D+K*K ≤ K*(w+1) := by
    have h' : s*(w+1-s)+s*s=s*(w+1) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have h'' := Nat.mul_le_mul_left (K-s) (show K+s ≤ w+1 by omega)
    have he₁ : (K-s)*(K+s)+s*(K+s)=K*(K+s) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel h₁]
    have he₂ : (K-s)*(w+1)+s*(w+1)=K*(w+1) := by
      rw [← Nat.add_mul,Nat.sub_add_cancel h₁]
    linarith only [h',h'',hs,he₁,he₂]
  have h₃ := Nat.mul_le_mul_left t h₀
  have h₄ := Nat.mul_le_mul_left (K*K) hw
  have h₅ := Nat.mul_le_mul_left (t*K) hK
  linarith only [h₃,h₄,h₅,Nat.zero_le (K*t)]

theorem large_flag_impossible35
    (ht : 0 < t) (hc : 3*t ≤ c) (hE : H+D = E) (hm : M+w=t) (hm' : K ≤ M)
    (hw : 2 ≤ w) (hw' : w ≤ D) (hwidth : 11*w ≤ 7*t)
    (hk : 40 ≤ K) (hk' : 4*K ≤ t) (hK : 80*t ≤ K*K)
    (he : K*t ≤ E+K*K+t) (hcrit : E*c ≤ r*t)
    (hsl : r*t < E*c+t+c) (hf : c*H + (M-K)*(D-w) < r*M+H*w)
    (hclip : ∃ s, s≤K ∧ 2*s≤w+1 ∧ D ≤ s*(w+1-s)) : False := by
  obtain ⟨s,hs,hs',hD⟩ := hclip
  have hub : D ≤ w*K := by
    have hs'' : 0 < s := by
      by_contra! hn
      rw [show s=0 by omega,Nat.zero_mul] at hD
      omega
    rw [Nat.mul_comm w K]
    exact hD.trans (Nat.mul_le_mul hs (by omega))
  have hq : c=t+(c-t) := by omega
  have h := reduce_flag34 hq hE hm (Nat.sub_add_cancel hm') hw' hsl hf
  apply Nat.not_le_of_gt (scale_flag35 ht hq (by omega) hw hK he hub hcrit h)
  rcases le_total (w+1) (2*K) with h|h
  · exact cap_small35 hk hk' hw h hs' hD
  · exact cap_big35 hk hwidth h hs hD

#print axioms scale_flag35
#print axioms cap_small35
#print axioms cap_big35
#print axioms large_flag_impossible35
end
end RectangularH3.FortyEight
