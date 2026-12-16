import AspectExit36

/-! A mixed endpoint of unbounded order for the actual word. The
    normalized rank decreases exponentially, while the allowed H
    decreases only linearly with the chosen order. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W n : ℕ}

theorem variable_endpoint37 {p T A R U : ℝ}
    (hn : 0 < n) (hp : 1/2 ≤ p) (hT : 1/2 ≤ T) (hA : A ≤ 1/512)
    (hr : 0 < R) (hr' : R ≤ 1/(8*3^n)) (hU : U ≤ 8/3) :
    MixedTest n p T A R U := by
  refine ⟨hn,hr,1/4,1/2,1/2,1/512,1/(8*3^n),8/3,?_,?_,?_,hp,?_,hT,hA,hr',hU,?_,?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h : ((8:ℝ)/3 / (1 - 1/512 / (1/4*(1/2))))^n ≤ 3^n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity)) ?_
    have h₃ : 0 < (3:ℝ)^n := by positivity
    field_simp
    linarith

theorem variable_probability37 (hb : 0 < b) (hn : n*n ≤ b) :
    1/2 ≤ distinctProb n b := by
  apply le_trans _ (distinctProb_lower hb n)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h : (n:ℝ)*n ≤ b := by exact_mod_cast hn
  have hh : (n:ℝ)*(n-1)/(2*b) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h,Nat.cast_nonneg (α:=ℝ) n]
  linarith only [hh]

theorem variable_gain37 {a b q H N : ℝ} (ha : 0<a) (hb : 0<b) (hq : 0<q)
    (hn : 16*((n:ℝ)+1) ≤ b) (hm : 192*((n:ℝ)+1)*H ≤ b*q)
    (hq' : 3*(a*b) ≤ 4*q^(n+1))
    (hN : 3*(a*b) ≤ 4*N) (hN' : N ≤ a*b) :
    1/2 ≤ ((1-q^n/q^(n+1)*((n:ℝ)+1)*(H/b))*min (q^(n+1)) N -
      ((n:ℝ)+1)*(N/b)) / (a*b) := by
  have h₁ : q^n/q^(n+1) = 1/q := by rw [pow_succ];field_simp
  have h₂ : 1/q*((n:ℝ)+1)*(H/b) ≤ 1/192 := by
    field_simp
    linarith only [hm]
  have h₃ : (3/4)*(a*b) ≤ min (q^(n+1)) N :=
    le_min (by linarith only [hq']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb).mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hb)]
  have h₅ := mul_le_mul (show (191:ℝ)/192 ≤ 1-1/q*((n:ℝ)+1)*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,mul_le_mul_of_nonneg_left hn ha.le,mul_pos ha hb,
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (n:ℝ)+1)]

theorem variable_cost37 {a b n H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 512*n*H ≤ b*b) : a*n*(H/b)/(a*b) ≤ 1/512 := by
  field_simp
  linarith only [hh]

theorem variable_test37 (ha : 0<a) (hb : 0<b) (hn : 0 < n)
    (hn₁ : (n+1)*(n+1) ≤ b) (hn₂ : 16*(n+1) ≤ b)
    (hq : 0 < q) (hq' : 3*(a*b) ≤ 4*q^(n+1)) (hq'' : (n+1)*q≤a)
    (hm : 192*(n+1)*H≤b*q) (hh : 512*(n+1)*H≤b*b)
    (hN : 3*(a*b) ≤ 4*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hr' : 8*3^(n+1)*ρ ≤ a*b) (hW : 3*W ≤ 8*(b*ρ)) :
    PointTest n b q a H N ρ ((a:ℝ)*b) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply variable_endpoint37 (by omega) (variable_probability37 hb hn₁)
  · rw [full_box33 (n:=n) hn hq ((Nat.mul_le_mul_right q (Nat.le_succ n)).trans hq''),
      full_box33 (n:=n+1) (by omega) hq hq'']
    unfold gain
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact variable_gain37 (n:=n) (q:=(q:ℝ)) (H:=(H:ℝ)) (N:=(N:ℝ)) ha' hb' (by exact_mod_cast hq) (by exact_mod_cast hn₂)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    exact variable_cost37 ha' hb' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hb')
  · have h : (8:ℝ)*3^(n+1)*ρ ≤ (a:ℝ)*b := by exact_mod_cast hr'
    apply (div_le_div_iff₀ (mul_pos ha' hb') (by positivity)).mpr
    linarith only [h]
  · have h : (3:ℝ)*W ≤ 8*((b:ℝ)*ρ) := by exact_mod_cast hW
    apply (div_le_iff₀ (mul_pos hb' hr₀)).mpr
    linarith only [h]

theorem variable_mark37 (hs : Strict a b c)
    (hc : 7*L a b ≤ c)
    (hn : 0<n) (hnb : (n+1)*(n+1) ≤ b) (hnq : (n+1)*q≤a)
    (hρq : 3^(n+1)*q ≤ 8*(n+1)*a)
    (hq : 16≤q) (hqa : 16*q≤a) (hN : 3*(a*b) ≤ 4*q^(n+1))
    (hqE : q ≤ deficit a b c / b)
    (h : WordWindow31 a b c H M) (hm : 192*(n+1)*H ≤ b*q) :
    ExitTest30 a b c H (expected a b c-8*q) (3*H) M := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hH := h.1
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm' := h.2.2.2.2.1
    unfold L at hm' ⊢
    omega
  have hρ : 0 < 3*H := by omega
  have ht : 16*(n+1)≤b := (Nat.mul_le_mul_right (n+1) hq).trans (by rw [Nat.mul_comm];exact hnq.trans hb)
  have hq₀ : 0<q := by omega
  have hmax : expected a b c-8*q ≤ a*b := by have := expected_pos_lt_product hs;omega
  have hmin : 3*(a*b) ≤ 4*(expected a b c-8*q) := by
    have h₁ := deficit_scale32 (q:=8) hs (by omega)
    have h₂ := Nat.mul_le_mul_left a (by omega : 40 ≤ b)
    rw [Nat.mul_comm a 40] at h₂
    unfold deficit at h₁
    omega
  have hbudget : 3*((H+3*H)*(L a b-M)) ≤ 8*(b*(3*H)) := by
    have hw : L a b-M ≤ 2*b := by unfold L;omega
    have h' := Nat.mul_le_mul_left H hw
    linarith only [h']
  have hh : 512*(n+1)*H ≤ b*b := by
    have h₁ := Nat.mul_le_mul_left b (by omega : 16*q ≤ b)
    rw [← Nat.mul_assoc,Nat.mul_comm b 16,Nat.mul_assoc] at h₁
    linarith only [h₁,hm,Nat.zero_le (b*q)]
  have hr : 8*3^(n+1)*(3*H) ≤ a*b := by
    have hx := Nat.mul_le_mul_left (3^(n+1)) hm
    have hy := Nat.mul_le_mul_right b hρq
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+1)
    linarith only [hx,hy]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨L a b-M,n,q,a,(a:ℝ)*b,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' hb',ha'.le,?_,?_,variable_test37 (by omega) (by omega) hn hnb ht
      hq₀ hN hnq hm hh hmin hmax hρ hr hbudget⟩
  · rw [full_box33 (n:=n+1) (by omega) hq₀ hnq]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

theorem variable_floor37 (hs : Strict a b c)
    (hc : 7*L a b ≤ c)
    (hn : 0<n) (hnb : (n+1)*(n+1) ≤ b) (hnq : (n+1)*q≤a)
    (hρq : 3^(n+1)*q ≤ 8*(n+1)*a)
    (hq : 16≤q) (hqa : 16*q≤a) (hN : 3*(a*b) ≤ 4*q^(n+1))
    (hqE : q ≤ deficit a b c / b) (he : deficit a b c ≤ q*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    b < 256*(n+1)*M := by
  have hb := hs.ordered₁
  by_contra! hM
  obtain ⟨h₁,h₂⟩ := aspect_mixed_axis35 hs hc hq he h
  have he' : 192*(n+1)*H ≤ b*q := by
    have h₃ := Nat.mul_le_mul_right q hM
    linarith only [Nat.mul_le_mul_left (n+1) h₂,h₃]
  have hm : 2*M ≤ b := (Nat.mul_le_mul_right M (by omega : 2 ≤ 256*(n+1))).trans hM
  exact genuine_plane33 hs hv ⟨8*q,M,3*H,by omega,by omega,le_rfl,by linarith only [h₂,Nat.zero_le (M*q)],
    variable_mark37 hs hc hn hnb hnq hρq hq hqa hN hqE h he'⟩

#print axioms variable_endpoint37
#print axioms variable_probability37
#print axioms variable_gain37
#print axioms variable_cost37
#print axioms variable_test37
#print axioms variable_mark37
#print axioms variable_floor37
end
end RectangularH3.FortyEight
