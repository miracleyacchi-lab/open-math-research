import HighWidth37
import QuadraticFloor38

/-! A finite-offset payment in every negative layer K≥17.
The slope is quantitative; no area or first-axis condition. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b t c E r M H D w K Q B n s : ℕ}

theorem small_clip38 (hk : 17≤K) (hw : K≤w)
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

theorem small_high38 (ht : 0<t) (hk : 17≤K) (hw : 16*w≤9*t)
    (hc : c=t+Q) (hq : 15*t≤2*Q) (hQ : 8*t*t≤Q*(K*K))
    (he : K*t≤E+K*K)
    (hcrit : E*c≤r*t) (hclip : 32*D+23*(K*K)≤32*w*K)
    (h : r*w < t+c+E*w+t*w+D*(Q+K)) : False := by
  have h₁ : w*E*Q < (t+c)*t + w*t*t + D*Q*t + D*K*t := by
    have h₀ := Nat.mul_le_mul_left w hcrit
    have h' := Nat.mul_lt_mul_of_pos_right h ht
    rw [hc] at h₀ h' ⊢
    linarith only [h₀,h']
  have h₂ := Nat.mul_le_mul_left (w*Q) he
  have h₃ := Nat.mul_le_mul_right ((K*K)*Q) hw
  have h₄ := Nat.mul_le_mul_right (Q*t) hclip
  have h₅ := Nat.mul_le_mul_right (K*t)
    (show D≤w*K by linarith only [hclip,Nat.zero_le (K*K)])
  have h₆ := Nat.mul_le_mul_right ((K*K)*t) hw
  have h₇ := Nat.mul_le_mul_right t (show 3*(t+c)≤4*Q by omega)
  have h₈ := Nat.mul_le_mul_right (Q*t) (Nat.mul_le_mul hk hk)
  have h₉ := Nat.mul_le_mul_right (t*t) hw
  have h₁₀ := Nat.mul_le_mul_left t hQ
  have h₁₁ := Nat.mul_le_mul_right (K*K*t) hq
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,Nat.zero_le (Q*t*(K*K))]

theorem small_pay38 (ht : 0<t) (hk : 17≤K)
    (hc : c=t+Q) (hq : 15*t≤2*Q) (hQ : 8*t*t≤Q*(K*K))
    (he : E+B+K*K=K*t+K) (hsl : r*t<E*c+t+c)
    (hB : 4*B*t≤3*(K*K)*n) :
    ∃ g, r+t+g ≤ K*Q+E ∧ B*Q ≤ n*g := by
  have h₁ := congrArg (fun x : ℕ => x*Q) he
  have h₂ := Nat.mul_le_mul_right (K*Q) hk
  have h₃ := Nat.mul_le_mul_right Q (Nat.mul_le_mul hk hk)
  have h₄ : 4*((r+t)*t)+3*(Q*(K*K)) ≤ 4*((K*Q+E)*t) := by
    rw [hc] at hsl
    linarith only [hsl,h₁,h₂,h₃,hq,hQ,Nat.zero_le (B*Q),Nat.zero_le (Q*(K*K))]
  have h₅ : r+t ≤ K*Q+E := by
    apply Nat.le_of_mul_le_mul_right _ ht
    omega
  obtain ⟨g,hg⟩ := Nat.exists_eq_add_of_le h₅
  refine ⟨g,hg.ge,?_⟩
  rw [hg,Nat.add_mul (r+t) g t] at h₄
  have h₆ := Nat.mul_le_mul_left n (show 3*(Q*(K*K)) ≤ 4*(g*t) by omega)
  have h₇ := Nat.mul_le_mul_right Q hB
  apply Nat.le_of_mul_le_mul_right _ ht
  linarith only [h₆,h₇]

theorem quadratic_grid38 (hs : Strict a b c) (hk : 17≤K)
    (hlo : (K-1)*L a b < deficit a b c)
    (he : deficit a b c+B=K*(L a b+1-K))
    (hQ : 8*L a b*L a b ≤ (c-L a b)*(K*K))
    (hB : 4*B*L a b ≤ 3*(K*K)*((K-1)/16+1)) :
    GridSpan a b c (expected a b c) := by
  let t := L a b
  let r := expected a b c
  let E := deficit a b c
  let Q := c-t
  let n := (K-1)/16+1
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
  change 8*t*t ≤ Q*(K*K) at hQ
  have hq : 15*t≤2*Q := by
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
  change 4*B*t ≤ 3*(K*K)*n at hB
  have hBK : B≤K := by
    have h₂ := Nat.mul_le_mul ht'.2 (show n ≤ K by unfold n;omega)
    apply Nat.le_of_mul_le_mul_right _ ht.1
    linarith only [hB,h₂,Nat.zero_le (t*K)]
  apply grid_of_complex
  by_contra hf
  have hc₀ : 3*L a b≤c := hc
  obtain ⟨H,M,hv,h,_⟩ := all_depths33 hs (by omega) hf
  let w := t-M
  have hL : M≤t := h.1.2.2.2.2.1
  have hD : H+w<E := h.2.2.1
  have hsaturate : deficit a b c ≤ K*(L a b+1-K) := by change E≤K*(t+1-K);omega
  by_cases hsmall : K+M ≤ b
  · have hE' : deficit a b c ≤ (K-1+1)*L a b := by
      rw [Nat.sub_add_cancel (by omega : 1≤K)]
      change E ≤ K*t
      omega
    have hM := (quadratic_floor38 hs hc₀ (by omega : 16≤K-1) hlo.le hE' hv h.1).2
    have hn : n ≤ M := by unfold n;omega
    have hF := strict_flag34 (d:=M) hs hv h.1 hK hsaturate
      (fun p hp => Or.inl (le_min le_rfl (by omega)))
    have hP := paid_local35 hs hv hK hsmall he
    obtain ⟨g,hgap,hpay⟩ := small_pay38 ht.1 hk hc' hq hQ he' (slack34 hs) hB
    exact paid_impossible35 (Nat.sub_add_cancel hL) hD.le (by omega) hF hP hgap hpay hn
  have hw : K≤w := wide_polar37 ht.1 hc (by omega) (by omega)
    (critical34 hs) h.2.2.2.2.2.2.2
  have hM : K≤M ∧ 16*w≤9*t := by unfold w t L at *;omega
  have hroom : 2*(a+b)<r := by
    apply lt_trans _ (strict_labels28 hs)
    unfold t L at hc
    omega
  obtain ⟨s,hs₁,_,hs₃⟩ := actual_double35 hs hv hK hsaturate hroom
  have hclip := small_clip38 hk hw hs₁ hs₃
  have hF := strict_flag34 (d:=M-K) hs hv h.1 hK hsaturate
    (fun p hp => Or.inr (by omega))
  have hh := reduce_flag34 hc' (Nat.add_sub_of_le (show H≤E by omega))
    (Nat.add_sub_of_le hL) (Nat.sub_add_cancel hM.1) (by omega) (slack34 hs) hF
  exact small_high38 ht.1 hk hM.2 hc' hq hQ (by omega) (critical34 hs) hclip hh

#print axioms small_clip38
#print axioms small_high38
#print axioms small_pay38
#print axioms quadratic_grid38
end
end RectangularH3.FortyEight
