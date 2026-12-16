import QuarticExit35
import SlopeCaps35

/-! Mixed-range high-contact bound in the transition strip. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {t c E r M H D w K Q d : ℕ}

theorem scale_edge36
    (ht : 0 < t) (hc : c = t+Q) (hq : 2*t ≤ Q)
    (hK : 16*t ≤ 17*(K*K)) (he : 32*(K*t) ≤ 32*E+34*(K*K)) (hD : D ≤ w*K)
    (hcrit : E*c ≤ r*t) (h : r*w < t+c+E*w+t*w+D*(Q+K)) :
    32*w*K*t < 32*D*t + (67*w+68)*(K*K) := by
  have h₁ : w*E*Q < (t+c)*t + w*t*t + D*Q*t + D*K*t := by
    have h₀ := Nat.mul_le_mul_left w hcrit
    have h' := Nat.mul_lt_mul_of_pos_right h ht
    rw [hc] at h₀ h' ⊢
    linarith only [h₀,h']
  have h₂ := Nat.mul_le_mul_left (w*Q) he
  have h₃ := Nat.mul_le_mul (show t+c ≤ 2*Q by omega) hK
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul_left w hq) hK
  have h₅ := Nat.mul_le_mul hD (Nat.mul_le_mul_left K hq)
  suffices hlt : Q*(32*w*K*t) < Q*(32*D*t+(67*w+68)*(K*K)) from
    Nat.lt_of_mul_lt_mul_left hlt
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem edge_small36 {s : ℕ} (hK : 32 ≤ K) (hk : 24*K ≤ t)
    (hw : 2 ≤ w) (h : w+1 ≤ 2*K) (h₂ : 2*s ≤ w+1)
    (hs : D ≤ s*(w+1-s)) :
    32*D*t + (67*w+68)*(K*K) ≤ 32*w*K*t := by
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
  have h₆ := Nat.mul_le_mul_right (K*K) hw
  linarith only [h₃,h₄,h₅,h₆,Nat.zero_le (w*t)]

theorem edge_big36 {s : ℕ} (hK : 32 ≤ K)
    (hw : 9*w ≤ 4*t) (h : 2*K ≤ w+1) (h₁ : s≤K) (hs : D ≤ s*(w+1-s)) :
    32*D*t + (67*w+68)*(K*K) ≤ 32*w*K*t := by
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
  have h₆ := Nat.mul_le_mul_right (K*K) (show 63 ≤ w by omega)
  linarith only [h₃,h₄,h₅,h₆,Nat.zero_le (K*t)]

theorem edge_exit36
    (ht : 0 < t) (hc : 3*t ≤ c) (hE : H+D = E) (hm : M+w=t) (hm' : K ≤ M)
    (hw : 2 ≤ w) (hw' : w ≤ D) (hwidth : 9*w ≤ 4*t)
    (hk : 32 ≤ K) (hk' : 24*K ≤ t) (hK : 16*t ≤ 17*(K*K))
    (he : 32*(K*t) ≤ 32*E+34*(K*K)) (hcrit : E*c ≤ r*t)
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
  apply Nat.not_le_of_gt (scale_edge36 ht hq (by omega) hK he hub hcrit h)
  rcases le_total (w+1) (2*K) with h|h
  · exact edge_small36 hk hk' hw h hs' hD
  · exact edge_big36 hk hwidth h hs hD

#print axioms scale_edge36
#print axioms edge_small36
#print axioms edge_big36
#print axioms edge_exit36
end
end RectangularH3.FortyEight

/-! Mixed fourth-order obstruction at scale ab (not a²).
    This gives a lower bound proportional to the *second* axis,
    rather than the short axis or just the quota. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W : ℕ}

theorem edge_mixed_endpoint36 {p T A ρ U : ℝ}
    (hp : 9/10 ≤ p) (hT : 2/3 ≤ T) (hA : A ≤ 1/128)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/512) (hU : U ≤ 10/3) :
    MixedTest 4 p T A ρ U := by
  refine ⟨by decide,hr,1/8,9/10,2/3,1/128,1/512,10/3,?_,?_,?_,hp,?_,hT,hA,hr',hU,?_,?_⟩ <;>
    norm_num

theorem edge_mixed_gain36 {a b q H N : ℝ} (ha : 0<a) (hb : 1024≤b) (hq : 0<q)
    (hm : 128*H ≤ b*q) (hq' : 3*(a*b) ≤ 4*q^4)
    (hN : 7*(a*b) ≤ 10*N) (hN' : N ≤ a*b) :
    2/3 ≤ ((1 - (q^3 / q^4)*4*(H/b)) * min (q^4) N - 4*(N/b)) / (a*b) := by
  have hb' : 0<b := by linarith
  have h₁ : q^3 / q^4 = 1/q := by field_simp
  have h₂ : 1/q*4*(H/b) ≤ 1/32 := by
    field_simp
    linarith only [hm]
  have h₃ : (7/10)*(a*b) ≤ min (q^4) N :=
    le_min (by linarith only [hq',mul_pos ha hb']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb').mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hb')]
  have h₅ := mul_le_mul (show (31:ℝ)/32 ≤ 1-1/q*4*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,h₄,mul_le_mul_of_nonneg_left hb ha.le,ha]

theorem edge_mixed_cost36 {a b H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 512*H ≤ b*b) : a*4*(H/b)/(a*b) ≤ 1/128 := by
  field_simp
  linarith only [hh]

theorem edge_mixed_test36 (ha : 0<a) (hb : 1024≤b)
    (hq : 0 < q) (hq' : 3*(a*b) ≤ 4*q^4) (hq'' : 4*q≤a)
    (hm : 128*H≤b*q) (hh : 512*H≤b*b)
    (hN : 7*(a*b) ≤ 10*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hr' : 512*ρ ≤ a*b) (hW : 3*W ≤ 10*(b*ρ)) :
    PointTest 3 b q a H N ρ ((a:ℝ)*b) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply edge_mixed_endpoint36 (fourth_probability35 (by omega : 60 ≤ b))
  · unfold gain
    rw [full_box33 (n:=3) (by decide) hq (by omega),
      full_box33 (n:=4) (by decide) hq hq'']
    norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.reduceAdd]
    exact edge_mixed_gain36 ha' (by exact_mod_cast hb) (by exact_mod_cast hq)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
    exact edge_mixed_cost36 ha' hb' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hb')
  · have h : (512:ℝ)*ρ ≤ (a:ℝ)*b := by exact_mod_cast hr'
    apply (div_le_iff₀ (mul_pos ha' hb')).mpr
    linarith only [h]
  · have h : (3:ℝ)*W ≤ 10*((b:ℝ)*ρ) := by exact_mod_cast hW
    apply (div_le_iff₀ (mul_pos hb' hr₀)).mpr
    linarith only [h]

theorem edge_mixed_mark36 (hs : Strict a b c)
    (hc : 3*L a b ≤ c)
    (hb₀ : 1024≤b) (hb₁ : 3*a≤2*b) (hq : 16≤q) (hqa : 4*q≤a) (hN : 3*(a*b) ≤ 4*q^4)
    (hqE : q ≤ deficit a b c / b)
    (h : WordWindow31 a b c H M) (hm : 128*H ≤ b*q) :
    ExitTest30 a b c H (expected a b c-4*q) H M := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hH := h.1
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm' := h.2.2.2.2.1
    unfold L at hm' ⊢
    omega
  have hρ : 0 < H := by omega
  have ht : 4*q≤a := by omega
  have hq₀ : 0<q := by omega
  have hmax : expected a b c-4*q ≤ a*b := by have := expected_pos_lt_product hs;omega
  have hmin : 7*(a*b) ≤ 10*(expected a b c-4*q) := by
    have h₁ := deficit_scale32 (q:=4) hs (by omega)
    have h₂ := Nat.mul_le_mul_left a (by omega : 40 ≤ b)
    rw [Nat.mul_comm a 40] at h₂
    unfold deficit at h₁
    omega
  have hbudget : 3*((H+H)*(L a b-M)) ≤ 10*(b*H) := by
    have hw : 3*(L a b-M) ≤ 5*b := by unfold L;omega
    have h' := Nat.mul_le_mul_left H hw
    linarith only [h']
  have hh : 512*H ≤ b*b := by
    have h₁ := Nat.mul_le_mul_left b (by omega : 4*q ≤ b)
    rw [← Nat.mul_assoc,Nat.mul_comm b 4,Nat.mul_assoc] at h₁
    omega
  have hr : 512*H ≤ a*b := by
    have h₁ := Nat.mul_le_mul_left b hqa
    rw [← Nat.mul_assoc,Nat.mul_comm b 4,Nat.mul_assoc,Nat.mul_comm b a] at h₁
    omega
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨L a b-M,3,q,a,(a:ℝ)*b,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' hb',ha'.le,?_,?_,edge_mixed_test36 (by omega) (by omega)
      hq₀ hN ht hm hh hmin hmax hρ hr hbudget⟩
  · rw [full_box33 (n:=4) (by decide) hq₀ ht]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

theorem edge_mixed_axis36 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (he : deficit a b c ≤ (q+1)*L a b)
    (h : WordWindow31 a b c H M) :
    2*H ≤ a*M ∧ H ≤ 2*M*q := by
  let t := L a b
  let r := expected a b c
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 2 ≤ t ∧ b ≤ t := by unfold t L;omega
  have hc' : 2 ≤ c := by omega
  have hr : r ≤ c*(q+2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    have h₁ : r*t < deficit a b c*c + t + c := slack34 hs
    have h₂ := Nat.mul_le_mul_right c he
    have h₃ := Nat.mul_le_mul_left c ht.1
    have h₄ := Nat.mul_le_mul_right t hc'
    unfold t at *
    linarith only [h₁,h₂,h₃,h₄]
  have hslope : (c-t)*H < r*M := by
    have h₀ : (c-t)*H+t*H=c*H := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    have h₁ : c*H<H*(t-M)+r*M := h.2.2.2.2.2
    have h₂ := Nat.mul_le_mul_left H (show t-M≤t by omega)
    rw [Nat.mul_comm H t] at h₂
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    have h₀ := Nat.mul_le_mul_right H (by omega : 2*b≤c-t)
    have h₁ : r*M ≤ a*b*M := Nat.mul_le_mul_right M (expected_pos_lt_product hs).2.le
    linarith only [h₀,hslope,h₁]
  · have h₀ : 2*H < 3*(q+2)*M := by
      suffices hh : c*(2*H)<c*(3*(q+2)*M) from Nat.lt_of_mul_lt_mul_left hh
      have h₁ := Nat.mul_le_mul_right H (show 2*c≤3*(c-t) by omega)
      have h₂ := Nat.mul_le_mul_right M hr
      linarith only [h₁,hslope,h₂]
    have h₁ := Nat.mul_le_mul_right M hq
    linarith only [h₀,h₁,Nat.zero_le M]

theorem edge_mixed_floor36 (hs : Strict a b c)
    (hc : 3*L a b ≤ c)
    (hb₀ : 1024≤b) (hb₁ : 3*a≤2*b) (hq : 16≤q) (hqa : 4*q≤a) (hN : 3*(a*b) ≤ 4*q^4)
    (hqE : q ≤ deficit a b c / b) (he : deficit a b c ≤ (q+1)*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    b < 256*M := by
  have hb := hs.ordered₁
  by_contra! hM
  obtain ⟨h₁,h₂⟩ := edge_mixed_axis36 hs hc hq he h
  have he' : 128*H ≤ b*q := by
    have h₃ := Nat.mul_le_mul_right q hM
    linarith only [h₂,h₃]
  exact genuine_plane33 hs hv ⟨4*q,M,H,by omega,by omega,le_rfl,by linarith only [h₂,Nat.zero_le (M*q)],
    edge_mixed_mark36 hs hc hb₀ hb₁ hq hqa hN hqE h he'⟩

#print axioms edge_mixed_endpoint36
#print axioms edge_mixed_gain36
#print axioms edge_mixed_cost36
#print axioms edge_mixed_test36
#print axioms edge_mixed_mark36
#print axioms edge_mixed_axis36
#print axioms edge_mixed_floor36
end
end RectangularH3.FortyEight
