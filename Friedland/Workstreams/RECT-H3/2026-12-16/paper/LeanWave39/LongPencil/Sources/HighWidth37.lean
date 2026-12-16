import AspectTerminal36

/-! A high-contact exclusion independent of the third-axis slope.
    This uses the exact falling cost, not an assumed pure-arm rank. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b t c E r M H D w K Q B s : ℕ}

theorem wide_polar37 (ht : 0 < t) (hc : 3*t ≤ c)
    (hk : 16 ≤ K) (hE : K*t ≤ E+2*t)
    (hcrit : E*c ≤ r*t) (hp : 2*(r-E) < (w+1)*(c-w)) : K ≤ w := by
  by_contra! hn
  have h₀ := hp.trans_le (Nat.mul_le_mul (show w+1 ≤ K by omega) (Nat.sub_le c w))
  have h₁ := Nat.mul_lt_mul_of_pos_right
    (show 2*r < K*c+2*E by omega) ht
  have h₂ := Nat.mul_le_mul_right (c-t) hE
  have h₃ := Nat.mul_le_mul_left (K*t) hc
  have h₄ := Nat.mul_le_mul_right (t*c) hk
  have h₅ : t+(c-t)=c := by omega
  have h₆ : E*t+E*(c-t)=E*c := by rw [← Nat.mul_add,h₅]
  have h₇ : K*t*t+K*t*(c-t)=K*t*c := by rw [← Nat.mul_add,h₅]
  have h₈ := Nat.mul_le_mul_left t (Nat.sub_le c t)
  linarith only [h₁,h₂,h₃,h₄,h₆,h₇,h₈,hcrit,Nat.zero_le (t*c),Nat.zero_le (K*t*t)]

theorem exact_clip37 (hk : 80≤K) (hw : K≤w)
    (hs : s≤K) (hD : D≤s*(w+1-s)) :
    32*D+23*(K*K)≤32*w*K := by
  have hd : s*(w+1-s)+s*s=s*(w+1) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have h₁ : 4*s*(K+1)≤4*s*s+(K+1)*(K+1) := by
    rcases le_total (2*s) (K+1) with h|h
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
      rw [hu]
      linarith only [Nat.zero_le (u*u)]
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
      have hh := congrArg (fun x : ℕ => x*x) hu
      have hh' := congrArg (fun x : ℕ => x*(K+1)) hu
      linarith only [hh,hh',Nat.zero_le (u*u)]
  have h₂ : s*w+K*K≤K*w+s*K := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hs
    rw [hv] at hw ⊢
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hw
    rw [hu]
    linarith only [Nat.zero_le (u*v)]
  have h₃ := Nat.mul_le_mul_left K hk
  linarith only [hD,hd,h₁,h₂,h₃,hk]

theorem wide_axis37 (ht : 0<t) (hk : 80≤K)
    (hb : t≤2*b) (hc : c=t+Q) (hq : 2*t≤Q)
    (he : E ≤ K*t) (hr : r+E=a*b)
    (hsl : r*t < E*c+t+c) (hw : w≤a+K) :
    w*t ≤ 5*K*Q := by
  have h₀ := Nat.mul_le_mul_right (t+c) he
  have h₁ := Nat.mul_le_mul_left (K*t) (show t+c≤2*Q by omega)
  have h₂ := Nat.mul_le_mul_left a hb
  have h₃ := Nat.mul_le_mul_right t h₂
  have h₄ := congrArg (fun x : ℕ => x*t) hr
  have h₅ := Nat.mul_le_mul_right (t*t) hw
  have h₆ := Nat.mul_le_mul_left (K*t) hq
  have h₇ := Nat.mul_le_mul_right Q (show 8 ≤ K*t by
    have := Nat.le_mul_of_pos_right K ht;omega)
  apply Nat.le_of_mul_le_mul_right _ ht
  linarith only [hsl,h₀,h₁,h₃,h₄,h₅,h₆,h₇,hq,hc]

theorem high_imp37 (ht : 0<t) (hk : 80≤K)
    (hKK : K*K≤t) (hw : 32*w≤17*t)
    (hc : c=t+Q) (hq : 2*t≤Q) (hwt : w*t ≤ 5*K*Q)
    (he : E+B+K*K=K*t+K) (hpay : 32*w*B ≤ t*(K*K))
    (hcrit : E*c≤r*t) (hclip : 32*D+23*(K*K)≤32*w*K)
    (h : r*w < t+c+E*w+t*w+D*(Q+K)) : False := by
  have h₁ : w*E*Q < (t+c)*t + w*t*t + D*Q*t + D*K*t := by
    have h₀ := Nat.mul_le_mul_left w hcrit
    have h' := Nat.mul_lt_mul_of_pos_right h ht
    rw [hc] at h₀ h' ⊢
    linarith only [h₀,h']
  have h₂ := congrArg (fun x : ℕ => x*(w*Q)) he
  have h₃ := Nat.mul_le_mul_right Q hpay
  have h₄ := Nat.mul_le_mul_right ((K*K)*Q) hw
  have h₅ := Nat.mul_le_mul_right (Q*t) hclip
  have h₆ := Nat.mul_le_mul_right t hwt
  have h₇ := Nat.mul_le_mul_right (K*K) hwt
  have h₈ := Nat.mul_le_mul_left (K*Q) hKK
  have h₉ := Nat.mul_le_mul_right (K*t) (show D≤w*K by linarith only [hclip,Nat.zero_le (K*K)])
  have h₁₀ := Nat.mul_le_mul_right t (show t+c ≤ 2*Q by omega)
  have h₁₁ := Nat.mul_le_mul_right (K*Q*t) hk
  have h₁₂ := Nat.mul_le_mul_right (Q*t) hk
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,Nat.zero_le (Q*t),Nat.zero_le (K*w*Q)]

theorem high_word37 (hs : Strict a b c) (hc : 3*L a b≤c)
    (hk : 80≤K) (hKK : K*K≤L a b)
    (he : deficit a b c+B=K*(L a b+1-K)) (hlo : (K-1)*L a b < deficit a b c)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M)
    (hwide : b < K+M) :
    L a b*(K*K)<32*(L a b-M)*B := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  let w := L a b-M
  let Q := c-t
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0<t ∧ b≤t ∧ t≤2*b := by unfold t L;omega
  have h₀ := Nat.mul_le_mul_left K hk
  rw [Nat.mul_comm K 80] at h₀
  have h₁ : (K-1)*L a b + L a b = K*L a b := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega : 0<K))]
  have hE : E ≤ K*t := by
    have h₀' := Nat.mul_le_mul_left K (show L a b+1-K≤L a b by omega)
    unfold E t
    omega
  have hK : K ≤ a := by
    have hscale := deficit_scale32 (q:=4) hs (by omega)
    have hmul := Nat.mul_le_mul_left K (show b≤L a b from ht.2.1)
    have hl := Nat.mul_le_mul_right (L a b) hk
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
    linarith only [hscale,hmul,hl,hlo,h₁,Nat.zero_le (L a b)]
  have hL : M≤L a b := h.1.2.2.2.2.1
  have hD := h.2.2.1
  have hw : K ≤ w := wide_polar37 ht.1 hc (by omega)
    (by unfold t;omega) (critical34 hs) h.2.2.2.2.2.2.2
  have hM : K≤M ∧ 32*w≤17*t ∧ w≤a+K := by
    unfold w t L at *
    omega
  have hroom : 2*(a+b)<r := by
    apply lt_trans _ (strict_labels28 hs)
    unfold L at hc hKK
    omega
  have hsaturate : deficit a b c ≤ K*(L a b+1-K) := by omega
  obtain ⟨s,hs₁,_,hs₃⟩ := actual_double35 hs hv hK hsaturate hroom
  have hclip := exact_clip37 hk hw hs₁ hs₃
  have hF := strict_flag34 (d:=M-K) hs hv h.1 hK hsaturate
    (fun p hp => Or.inr (by omega))
  have hq : 2*t≤Q := by unfold Q t;omega
  have hq' : c=t+Q := by omega
  have hf := reduce_flag34 hq' (Nat.add_sub_of_le (show H≤E by unfold E;omega))
    (Nat.add_sub_of_le hL) (Nat.sub_add_cancel hM.1) (by unfold E t;omega) (slack34 hs) hF
  have hr : r+E=a*b := Nat.add_sub_of_le (expected_pos_lt_product hs).2.le
  have hwt := wide_axis37 ht.1 hk ht.2.2 hq' hq hE hr (slack34 hs) hM.2.2
  have he' : E+B+K*K=K*t+K := by
    unfold E t
    rw [he,← Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_add,Nat.mul_one]
  by_contra! hpay
  exact high_imp37 ht.1 hk hKK hM.2.1 hq' hq hwt he' hpay (critical34 hs) hclip hf

theorem narrow_contact37 (hs : Strict a b c) (hc : 3*L a b≤c)
    (hk : 80≤K) (hKK : K*K≤L a b)
    (he : deficit a b c+B=K*(L a b+1-K)) (hlo : (K-1)*L a b < deficit a b c)
    (hv : GenuineMax33 a b c H M) (h : SharpWindow33 a b c H M)
    (hpay : 32*B≤K*K ∨ 32*(a+K)*B≤L a b*(K*K)) :
    K+M ≤ b := by
  by_contra! hwide
  have h₀ := high_word37 hs hc hk hKK he hlo hv h hwide
  rcases hpay with h₁|h₁
  · have h₂ := Nat.mul_le_mul (Nat.sub_le (L a b) M) h₁
    linarith only [h₀,h₂]
  · have hb := hs.ordered₁
    have h₂ := Nat.mul_le_mul_right B
      (show 32*(L a b-M)≤32*(a+K) by unfold L;omega)
    omega

#print axioms wide_polar37
#print axioms exact_clip37
#print axioms wide_axis37
#print axioms high_imp37
#print axioms high_word37
#print axioms narrow_contact37
end
end RectangularH3.FortyEight
