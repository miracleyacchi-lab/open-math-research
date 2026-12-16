import JointFlag36
import FlagCuts34

/-! The exact charged flag at thickness M removes the rounding loss
from the mixed slope. The pencil gates below only use integer
inequalities, including the small axis allowed by the hypotheses. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c r E H M T Q w t : ℕ}

theorem slope_charge39 (ht : 0<T) (hq : 2*T ≤ Q) (hm : M+w=T)
    (he : H+w≤E) (hr : E*(T+Q) ≤ r*T)
    (hc : r*(T+(T+Q)) + (T+Q)*H + M*(E-H-w) < (r+E)*(T+Q)+(r*M+H*w)) :
    2*H*T < (2*E+T)*M := by
  have h₁ : M*(E-H-w)+M*H+M*w=M*E := by
    rw [← Nat.mul_add,← Nat.mul_add,show E-H-w+H+w=E by omega]
  have h₂ := congrArg (fun x : ℕ => H*x) hm
  have h₃ := congrArg (fun x : ℕ => r*x) hm
  have h₄ : r*w + H*Q + M*E < E*(T+Q)+M*w := by
    linarith only [hc,h₁,h₂,h₃]
  have h₅ := Nat.mul_lt_mul_of_pos_right h₄ ht
  have h₆ := congrArg (fun x : ℕ => E*(T+Q)*x) hm
  have h₇ := Nat.mul_le_mul_right w hr
  have h₈ := Nat.mul_le_mul_left (M*T) (show 2*w ≤ Q by omega)
  suffices hx : Q*(2*H*T) < Q*((2*E+T)*M) from Nat.lt_of_mul_lt_mul_left hx
  linarith only [h₅,h₆,h₇,h₈]

theorem charged_slope39 (hs : Strict a b c) (hc : 3*L a b≤c) (hf : ¬SpanAt a b c)
    (hv : JointGenuine36 a b c H M) (h : SharpWindow33 a b c H M)
    (hm : 2*M≤a) :
    2*H*L a b < (2*deficit a b c+L a b)*M ∧ 4*H < (a+2)*M := by
  let T := L a b
  let E := deficit a b c
  let Q := c-T
  let K := a-M
  have ha := hs.first
  have hb := hs.ordered₁
  have hM := h.1.2.2.1
  have hT : 0<T ∧ b≤T := by unfold T L;omega
  have hE : 4*E ≤ a*b := deficit_scale32 hs (by omega)
  have hK : E≤K*(L a b+1-K) := by
    have h₀ : a*b ≤ 2*K*b := Nat.mul_le_mul_right _ (by unfold K;omega)
    have h₁ := Nat.mul_le_mul_left K (show b≤L a b+1-K by unfold K L;omega)
    linarith only [h₀,h₁,hE,Nat.zero_le E]
  have hf₀ := charged_flag36 (d:=M) hs hf hv h.1.2.2.2.2.1
    (show K≤a by unfold K;omega) hK (fun _ ht => Or.inl (le_min le_rfl (by unfold K at ht;omega)))
  have hc₀ : c = T+Q := by unfold Q T;omega
  have hR : expected a b c + E = a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hs' : 2*H*T < (2*E+T)*M := by
    apply slope_charge39 (Q:=Q) (r:=expected a b c) (w:=T-M) hT.1
      (by unfold Q T;omega) (Nat.add_sub_of_le h.1.2.2.2.2.1) h.2.2.1.le
    · rw [← hc₀]
      exact critical34 hs
    · rw [← hc₀,hR]
      rwa [show a+b+c-2=T+c by unfold T L;omega] at hf₀
  refine ⟨hs',?_⟩
  have h₀ := Nat.mul_le_mul_right M (hE.trans (Nat.mul_le_mul_left a hT.2))
  suffices h' : 4*H*T < (a+2)*M*T from Nat.lt_of_mul_lt_mul_right h'
  linarith only [hs',h₀]

theorem gate_min39 (ha : a≤b) (hr : 3*(a*b)≤4*r)
    (h : r < t*b+(a-t)*t) (ht : t≤a) : a<2*t := by
  by_contra! hn
  have h₁ := Nat.mul_le_mul (show a≤2*(a-t) by omega) (show b≤2*(b-t) by omega)
  have h₂ := congrArg (fun x : ℕ => x*b) (Nat.sub_add_cancel ht)
  have h₃ := congrArg (fun x : ℕ => (a-t)*x) (Nat.sub_add_cancel (ht.trans ha))
  linarith only [hr,h,h₁,h₂,h₃]

theorem gate_count39 (hb : 12≤b) (hr : 3*(a*b)≤4*r) :
    2*(a*b) < 3*(r-a+1) := by
  have h₁ := Nat.mul_le_mul_left a hb
  linarith only [h₁,hr,show r≤r-a+a by omega]

theorem gate_two39 (hE : 19*T ≤ 7*E)
    (hM : 15*M ≤ T) (hh : 2*H*T < (2*E+T)*M)
    (hc : 2*M*(E-H) ≤ (H+2*M)*(T-M)) : False := by
  have h₁ := Nat.mul_le_mul_left (2*M) (show E≤E-H+H by omega)
  have h₂ := congrArg (fun x : ℕ => (H+2*M)*x) (Nat.sub_add_cancel (show M≤T by omega))
  have h₃ := Nat.mul_le_mul_left M hE
  have h₄ := Nat.mul_le_mul_left H hM
  linarith only [h₁,h₂,h₃,h₄,hh,hc,Nat.zero_le (M*M)]

theorem gate_three39 (hE : 85*T ≤ 46*E)
    (hM : 24*M ≤ T) (hh : 2*H*T < (2*E+T)*M)
    (hc : 3*M*(E-H) ≤ (H+3*M)*(T-M)) : False := by
  have h₁ := Nat.mul_le_mul_left (3*M) (show E≤E-H+H by omega)
  have h₂ := congrArg (fun x : ℕ => (H+3*M)*x) (Nat.sub_add_cancel (show M≤T by omega))
  have h₃ := Nat.mul_le_mul_left M hE
  have h₄ := Nat.mul_le_mul_left H hM
  linarith only [h₁,h₂,h₃,h₄,hh,hc,Nat.zero_le (M*M)]

#print axioms slope_charge39
#print axioms charged_slope39
#print axioms gate_min39
#print axioms gate_count39
#print axioms gate_two39
#print axioms gate_three39
end
end RectangularH3.FortyEight
