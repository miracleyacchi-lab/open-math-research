import QuadraticGrid38
import JointFlag36

/-! All inequalities retain the actual Jacobian charge. Accounting
for the ceiling before high-contact clipping removes the need to
bound the extraneous (c+L)L term of the uncharged estimate. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K B H M t Q r E D w d j s : ℕ}

theorem reduced_charge39 (ht : 0<t) (hc : c=t+Q)
    (hr : r+E=a*b) (hcrit : E*c≤r*t) (hm : M+w=t) (hd : d+j=M)
    (hE : H+D=E) (hw : w≤D)
    (hf : r*(t+c)+c*H+d*(D-w)<a*b*c+(r*M+H*w)) :
    w*E*Q < D*Q*t+M*w*t+j*D*t := by
  have h₁ := congrArg (fun x : ℕ => r*x) hm
  have h₂ := congrArg (fun x : ℕ => H*x) hm
  have h₃ := congrArg (fun x : ℕ => D*x) hd
  have h₄ := congrArg (fun x : ℕ => D*x) hm
  have h₅ := congrArg (fun x : ℕ => d*x) (Nat.sub_add_cancel hw)
  have h₆ := Nat.mul_le_mul_right w (show d≤M by omega)
  have h₇ : r*w < D*Q+E*w+M*w+j*D := by
    rw [← hr,← hE,hc] at hf
    rw [← hE]
    linarith only [hf,h₁,h₂,h₃,h₄,h₅,h₆]
  rw [hc] at hcrit
  linarith only [Nat.mul_lt_mul_of_pos_right h₇ ht,Nat.mul_le_mul_left w hcrit]

theorem drop_charge39 (hm : M+w=t) (he : E+B+K*K=K*t+K)
    (hD : D+K*K ≤ w*K+K)
    (hf : w*E*Q < D*Q*t+M*w*t+j*D*t) :
    M*(K*K)*Q < M*K*Q+B*w*Q+M*w*t+j*D*t := by
  have h₁ := congrArg (fun x : ℕ => x*(K*K)*Q) hm
  have h₂ := congrArg (fun x : ℕ => x*K*Q) hm
  have h₃ := congrArg (fun x : ℕ => x*w*Q) he
  have h₄ := Nat.mul_le_mul_right (Q*t) hD
  linarith only [hf,h₁,h₂,h₃,h₄]

theorem low_charge39 (hk : 17≤K) (hm : M+w=t)
    (he : E+B+K*K=K*t+K) (hQ : 3*t*t ≤ Q*(K*K))
    (hB : 2*B*t≤M*(K*K)) (hE : H+D=E) (hH : K*M≤H+B)
    (hf : w*E*Q < D*Q*t+M*w*t+0*D*t) : False := by
  have h₁ := congrArg (fun x : ℕ => K*x) hm
  have h₂ := drop_charge39 hm he (by linarith only [h₁,hH,hE,he]) hf
  have h₃ := Nat.mul_le_mul_left (M*K*Q) hk
  have h₄ := Nat.mul_le_mul_left M hQ
  have h₅ := Nat.mul_le_mul_left (M*t) (show w≤t by omega)
  have h₆ := Nat.mul_le_mul_right Q hB
  have h₇ := Nat.mul_le_mul_left (B*Q) (show w≤t by omega)
  linarith only [h₂,h₃,h₄,h₅,h₆,h₇,Nat.zero_le (M*(K*K)*Q)]

theorem high_charge39 (hk : 17≤K) (hm : M+w=t)
    (he : E+B+K*K=K*t+K) (hQ : 3*t*t ≤ Q*(K*K))
    (hq : 5*t ≤ 2*Q) (hB : 20*B≤K*K) (hw : 16*w≤9*t)
    (hkw : K≤w) (ht : 16*K≤t) (hs : s≤K) (hD : D≤s*(w+1-s))
    (hf : w*E*Q < D*Q*t+M*w*t+K*D*t) : False := by
  have hclip := small_clip38 hk hkw hs hD
  have hd₀ : D≤w*K := by linarith only [hclip,Nat.zero_le (K*K)]
  have h₁ := Nat.mul_le_mul_left (K*t) hd₀
  have h₂ := Nat.mul_le_mul_left (w*Q) hB
  have h₃ := Nat.mul_le_mul_left (M*t) (show w≤t by omega)
  have h₄ := Nat.mul_le_mul_left M hQ
  by_cases hlarge : 2*K≤w
  · have h₅ : D+K*K≤w*K+K := by
      have hi : s*(w+1-s)+s*s=s*(w+1) := by
        rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hs
      have hj := Nat.mul_le_mul_left u (show K+s≤w+1 by omega)
      rw [hu] at hj ⊢
      linarith only [hj,hD,hi]
    have h₆ := drop_charge39 hm he h₅ hf
    have h₇ := Nat.mul_le_mul_left (M*K*Q) hk
    have h₈ := Nat.mul_le_mul_left (K*K*Q) (show 10*w≤13*M by omega)
    have h₉ := Nat.mul_le_mul_left (K*K*w) hq
    linarith only [h₁,h₂,h₃,h₄,h₆,h₇,h₈,h₉,Nat.zero_le (M*(K*K)*Q)]
  · have h₅ := congrArg (fun x : ℕ => x*w*Q) he
    have h₆ := Nat.mul_le_mul_right (Q*t) hclip
    have h₇ := Nat.mul_le_mul_left (K*K*Q) (show 8*w≤t by omega)
    have h₈ := Nat.mul_le_mul_left (K*K*Q) (show M≤t by omega)
    have h₉ := Nat.mul_le_mul_left (K*K*w) hq
    linarith only [hf,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,Nat.zero_le (t*(K*K)*Q),
      Nat.zero_le (K*w*Q)]

#print axioms reduced_charge39
#print axioms drop_charge39
#print axioms low_charge39
#print axioms high_charge39
end
end RectangularH3.FortyEight

/-! Joint maximal obstruction forced into a narrow low-contact strip.
No area or degree cut is required. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c K B : ℕ}

theorem charged_survivor39 (hs : Strict a b c) (hk : 17≤K)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hQ : 3*L a b*L a b ≤ (c-L a b)*(K*K))
    (hB : 20*B ≤ K*K) (hf : ¬ SpanAt a b c) :
    ∃ H M, JointGenuine36 a b c H M ∧ SharpWindow33 a b c H M ∧
      K+M≤b ∧ M*(K*K)<2*B*L a b ∧ 10*M<L a b := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  let Q := c-t
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t ∧ b≤t ∧ t≤2*b := by unfold t L;omega
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 17] at h₀
  change E+B=K*(t+1-K) at he
  change (K-1)*t<E at hlo
  have h₁ : (K-1)*t+t=K*t := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  have hK₀ : K≤t+1 := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
    omega
  have he' : E+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
  have ht' : 16*K ≤ t ∧ 16*(K*K)≤17*t := by omega
  change 3*t*t ≤ Q*(K*K) at hQ
  have hq : 5*t≤2*Q := by
    apply Nat.le_of_mul_le_mul_right _ ht.1
    linarith only [hQ,Nat.mul_le_mul_left Q ht'.2,Nat.zero_le (t*t)]
  have hc : 3*t≤c := by unfold Q at hq;omega
  have hc' : c=t+Q := by unfold Q;omega
  have hK : K ≤ a := by
    have hscale := deficit_scale32 (q:=4) hs (by unfold t at hc;omega)
    have hmul := Nat.mul_le_mul_left K (show b≤t from ht.2.1)
    have hl := Nat.mul_le_mul_right t hk
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
    change 4*E≤a*b at hscale
    linarith only [hscale,hmul,hl,hlo,h₁,Nat.zero_le t]
  have hc₀ : 3*L a b≤c := hc
  obtain ⟨H,M,hj,h⟩ := charged_sharp36 hs (by omega) hf
  have hv := hj.basic
  let w := t-M
  have hL : M≤t := h.1.2.2.2.2.1
  have hD : H+w<E := h.2.2.1
  have hsaturate : deficit a b c ≤ K*(L a b+1-K) := by change E≤K*(t+1-K);omega
  have hR : r+E=a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have h₀' := show a+b+c-2=t+c by unfold t L;omega
  have hm := Nat.add_sub_of_le hL
  have hED := Nat.add_sub_of_le (show H≤E by omega)
  by_cases hsmall : K+M ≤ b
  · have hF := charged_flag36 (d:=M) hs hf hj hL hK hsaturate
      (fun p hp => Or.inl (le_min le_rfl (by omega)))
    rw [h₀'] at hF
    have hP := paid_local35 hs hv hK hsmall he
    have hred := reduced_charge39 ht.1 hc' hR (critical34 hs) hm
      (Nat.add_zero M) hED (show w≤E-H by omega) hF
    have h₃ : M*(K*K)<2*B*t := by
      by_contra! hn
      exact low_charge39 hk hm he' hQ hn hED hP hred
    refine ⟨H,M,hj,h,hsmall,h₃,?_⟩
    suffices hx : 10*M*(K*K)<t*(K*K) from Nat.lt_of_mul_lt_mul_right hx
    linarith only [h₃,Nat.mul_le_mul_right t hB]
  have hw : K≤w := wide_polar37 ht.1 hc (by omega) (by omega)
    (critical34 hs) h.2.2.2.2.2.2.2
  have hM : K≤M ∧ 16*w≤9*t := by unfold w t L at *;omega
  have hroom : 2*(a+b)<r := by
    apply lt_trans _ (strict_labels28 hs)
    unfold t L at hc
    omega
  obtain ⟨s,hs₁,_,hs₃⟩ := actual_double35 hs hv hK hsaturate hroom
  have hF := charged_flag36 (d:=M-K) hs hf hj hL hK hsaturate
    (fun p hp => Or.inr (by omega))
  rw [h₀'] at hF
  have hred := reduced_charge39 ht.1 hc' hR (critical34 hs) hm
    (Nat.sub_add_cancel hM.1) hED (show w≤E-H by omega) hF
  exact (high_charge39 hk hm he' hQ hq hB hM.2 hw ht'.1 hs₁ hs₃ hred).elim

theorem third_scale39 (hs : Strict a b c) (hk : 17≤K)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hQ : 3*L a b*L a b ≤ (c-L a b)*(K*K))
    (hB : 2*B*L a b ≤ (K*K)*((K-1)/16+1)) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  let E := deficit a b c
  let n := (K-1)/16+1
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t ∧ b≤t := by unfold t L;omega
  change E+B=K*(t+1-K) at he
  change (K-1)*t<E at hlo
  have h₁ : (K-1)*t+t=K*t := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  have hK₀ : K≤t+1 := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at he
    omega
  have he' : E+B+K*K=K*t+K := by
    rw [he,← Nat.mul_add,Nat.sub_add_cancel hK₀,Nat.mul_add,Nat.mul_one]
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 17] at h₀
  have ht' : 16*K ≤ t ∧ 16*(K*K)≤17*t := by omega
  have hQ' : 3*t*t ≤ (c-t)*(K*K) := hQ
  have hc : 3*L a b ≤ c := by
    have hc' : 5*t≤2*(c-t) := by
      apply Nat.le_of_mul_le_mul_right _ ht.1
      linarith only [hQ',Nat.mul_le_mul_left (c-t) ht'.2,Nat.zero_le (t*t)]
    change 3*t≤c
    omega
  have hB' : 20*B≤K*K := by
    apply Nat.le_of_mul_le_mul_right _ ht.1
    have := Nat.mul_le_mul_left (K*K) (show 10*n≤t by unfold n;omega)
    change 2*B*t ≤ (K*K)*n at hB
    linarith only [this,hB]
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,M,hj,h,_,hbad,_⟩ := charged_survivor39 hs hk hlo he hQ hB' hf
  have hE' : deficit a b c ≤ (K-1+1)*L a b := by
    rw [Nat.sub_add_cancel (by omega : 1≤K)]
    change E ≤ K*t
    omega
  have hM := (quadratic_floor38 hs hc (by omega : 16≤K-1) hlo.le hE' hj.basic h.1).2
  have hn : n≤M := by unfold n;omega
  have h₆ := Nat.mul_le_mul_left (K*K) hn
  rw [Nat.mul_comm (K*K) M] at h₆
  exact (not_lt_of_ge (hB.trans h₆)) hbad

#print axioms charged_survivor39
#print axioms third_scale39
end
end RectangularH3.FortyEight
