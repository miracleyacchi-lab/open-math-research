import EdgeExit36

import AspectTerminal36

/-! Sixth order mixed exit at the a² scale. No aspect bound. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W v : ℕ}

theorem sixth_probability38 (hb : 250 ≤ b) :
    47/50 ≤ distinctProb 6 b := by
  have hb' : (250 : ℝ) ≤ b := by exact_mod_cast hb
  apply le_trans _ (distinctProb_lower (by omega : 0 < b) 6)
  have h₀ : 0 < (b : ℝ) := by linarith
  norm_num
  field_simp
  linarith

theorem six_endpoint38 {p T A ρ U : ℝ}
    (hp : 47/50 ≤ p) (hT : 2/3 ≤ T) (hA : A ≤ 1/384)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/578) (hU : U ≤ 5/2) :
    MixedTest 6 p T A ρ U := by
  refine ⟨by decide,hr,1/5,47/50,2/3,1/384,1/578,5/2,?_,?_,?_,hp,?_,hT,hA,hr',hU,?_,?_⟩ <;>
    norm_num

theorem six_gain38 {a b v q H N : ℝ} (ha : 0<a) (hb : 0<b) (hv : 250≤v) (hq : 0<q)
    (hm : 120*H ≤ b*q) (hq' : a*v ≤ q^6)
    (hN : 3*(a*v) ≤ 4*N) (hN' : N ≤ a*b) :
    2/3 ≤ ((1 - (q^5 / q^6)*6*(H/b)) * min (q^6) N - 6*(N/b)) / (a*v) := by
  have hv' : 0<v := by linarith
  have h₁ : q^5 / q^6 = 1/q := by field_simp
  have h₂ : 1/q*6*(H/b) ≤ 1/20 := by
    field_simp
    linarith only [hm]
  have h₃ : (3/4)*(a*v) ≤ min (q^6) N :=
    le_min (by linarith only [hq',mul_pos ha hv']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb).mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hv')]
  have h₅ := mul_le_mul (show (19:ℝ)/20 ≤ 1-1/q*6*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,h₄,mul_le_mul_of_nonneg_left hv ha.le,ha]

theorem six_cost38 {a b v H : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hh : 2304*H ≤ b*v) : a*6*(H/b)/(a*v) ≤ 1/384 := by
  field_simp
  linarith only [hh]

theorem six_test38 (ha : 0<a) (hb : 250≤b) (hv : 250≤v)
    (hq : 0 < q) (hq' : a*v ≤ q^6) (hq'' : 6*q≤a)
    (hm : 120*H≤b*q) (hh : 2304*H≤b*v)
    (hN : 3*(a*v) ≤ 4*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hr' : 578*ρ ≤ a*v) (hW : 2*W ≤ 5*(b*ρ)) :
    PointTest 5 b q a H N ρ ((a:ℝ)*v) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply six_endpoint38 (sixth_probability38 hb)
  · unfold gain
    rw [full_box33 (n:=5) (by decide) hq (by omega),
      full_box33 (n:=6) (by decide) hq hq'']
    norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.reduceAdd]
    exact six_gain38 ha' hb' (by exact_mod_cast hv) (by exact_mod_cast hq)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
    exact six_cost38 ha' hb' hv' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hv')
  · have h : (578:ℝ)*ρ ≤ (a:ℝ)*v := by exact_mod_cast hr'
    apply (div_le_iff₀ (mul_pos ha' hv')).mpr
    linarith only [h]
  · have h : 2*(W:ℝ) ≤ 5*((b:ℝ)*ρ) := by exact_mod_cast hW
    apply (div_le_iff₀ (mul_pos hb' hr₀)).mpr
    linarith only [h]

theorem tight_middle38 (hs : Strict a b c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b) (has : 17*q≤a) (haq : a≤q^3)
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    2*q < H := by
  by_contra! hn
  have hc := horizon36 hs (by omega : 16 ≤ q+1) (by omega) he
  have hb := hs.ordered₁
  have hH := h.1
  have hM := h.2.2.1
  refine genuine_plane33 hs hu ⟨10*q,1,4*H,by omega,by omega,hM,by rw [Nat.mul_one];omega,?_⟩
  have hbox : a*a ≤ q^6 := by
    rw [show 6=3+3 by decide,pow_add]
    exact Nat.mul_le_mul haq haq
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm' := h.2.2.2.2.1
    unfold L at hm' ⊢
    omega
  have hq₀ : 0<q := by omega
  have ht : 6*q≤a := by omega
  have hρ : 0<4*H := by omega
  have hmax : expected a b c-10*q ≤ a*b := by have := expected_pos_lt_product hs;omega
  have hmin : 3*(a*b) ≤ 4*(expected a b c-10*q) := by
    have h₁ := deficit_scale32 (q:=8) hs (by omega)
    have h₂ := Nat.mul_le_mul_left a (by omega : 40 ≤ b)
    rw [Nat.mul_comm a 40] at h₂
    unfold deficit at h₁
    omega
  have hbudget : 2*((H+4*H)*(L a b-M)) ≤ 5*(b*(4*H)) := by
    have h' := Nat.mul_le_mul_left H (show L a b-M≤2*b by unfold L;omega)
    linarith only [h']
  have hlow : 4624*q ≤ a*a := by
    have h₁ := Nat.mul_le_mul (by omega : 272 ≤ a) has
    linarith only [h₁]
  have hh : 2304*H ≤ b*a := by
    have h₁ := Nat.mul_le_mul_right a hb
    omega
  have hr : 578*(4*H) ≤ a*a := by omega
  have hqv : 120*H ≤ b*q := by
    have h₁ := Nat.mul_le_mul_right q (show 240≤b by omega)
    omega
  have hmn := le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left a hb)) hmin
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hqE := (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr
    ((Nat.mul_le_mul_left q (show b≤L a b by unfold L;omega)).trans hlo)
  refine ⟨L a b-M,5,q,a,(a:ℝ)*a,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' ha',ha'.le,?_,?_,six_test38 (by omega) (by omega) (by omega)
      hq₀ hbox ht hqv hh hmn hmax hρ hr hbudget⟩
  · rw [full_box33 (n:=6) (by decide) hq₀ ht]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he' : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he' j

#print axioms sixth_probability38
#print axioms six_endpoint38
#print axioms six_gain38
#print axioms six_cost38
#print axioms six_test38
#print axioms tight_middle38
end
end RectangularH3.FortyEight
