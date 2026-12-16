import SharpMixed33
import SharpResidual34

/-! Mixed fourth-order obstruction at scale ab (not a²).
    This gives a lower bound proportional to the *second* axis,
    rather than the short axis or just the quota. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W : ℕ}

theorem fourth_endpoint35 {p T A ρ U : ℝ}
    (hp : 9/10 ≤ p) (hT : 1/4 ≤ T) (hA : A ≤ 1/512)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/32) (hU : U ≤ 11/8) :
    MixedTest 4 p T A ρ U := by
  refine ⟨by decide,hr,1/8,9/10,1/4,1/512,1/32,11/8,?_,?_,?_,hp,?_,hT,hA,hr',hU,?_,?_⟩ <;>
    norm_num

theorem fourth_probability35 (hb : 60 ≤ b) :
    9/10 ≤ distinctProb 4 b := by
  have hb' : (60 : ℝ) ≤ b := by exact_mod_cast hb
  apply le_trans _ (distinctProb_lower (by omega : 0 < b) 4)
  have h₀ : 0 < (b : ℝ) := by linarith
  norm_num
  field_simp
  linarith

theorem fourth_gain35 {a b q H N : ℝ} (ha : 0<a) (hb : 512≤b) (hq : 0<q)
    (hm : 6*H ≤ b*q) (hq' : a*b ≤ q^4)
    (hN : 7*(a*b) ≤ 8*N) (hN' : N ≤ a*b) :
    1/4 ≤ ((1 - (q^3 / q^4)*4*(H/b)) * min (q^4) N - 4*(N/b)) / (a*b) := by
  have hb' : 0<b := by linarith
  have h₁ : q^3 / q^4 = 1/q := by field_simp
  have h₂ : 1/q*4*(H/b) ≤ 2/3 := by
    field_simp
    linarith only [hm]
  have h₃ : (7/8)*(a*b) ≤ min (q^4) N :=
    le_min (by linarith only [hq',mul_pos ha hb']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb').mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hb')]
  have h₅ := mul_le_mul (show (1:ℝ)/3 ≤ 1-1/q*4*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,h₄,mul_le_mul_of_nonneg_left hb ha.le,ha]

theorem fourth_cost35 {a b H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : 2048*H ≤ b*b) : a*4*(H/b)/(a*b) ≤ 1/512 := by
  field_simp
  linarith only [hh]

theorem fourth_test35 (ha : 0<a) (hb : 512≤b)
    (hq : 0 < q) (hq' : a*b ≤ q^4) (hq'' : 4*q≤a)
    (hm : 6*H≤b*q) (hh : 2048*H≤b*b)
    (hN : 7*(a*b) ≤ 8*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hr' : 32*ρ ≤ a*b) (hW : 8*W ≤ 11*(b*ρ)) :
    PointTest 3 b q a H N ρ ((a:ℝ)*b) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply fourth_endpoint35 (fourth_probability35 (by omega : 60 ≤ b))
  · unfold gain
    rw [full_box33 (n:=3) (by decide) hq (by omega),
      full_box33 (n:=4) (by decide) hq hq'']
    norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.reduceAdd]
    exact fourth_gain35 ha' (by exact_mod_cast hb) (by exact_mod_cast hq)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
    exact fourth_cost35 ha' hb' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hb')
  · have h : (32:ℝ)*ρ ≤ (a:ℝ)*b := by exact_mod_cast hr'
    apply (div_le_iff₀ (mul_pos ha' hb')).mpr
    linarith only [h]
  · have h : (8:ℝ)*W ≤ 11*((b:ℝ)*ρ) := by exact_mod_cast hW
    apply (div_le_iff₀ (mul_pos hb' hr₀)).mpr
    linarith only [h]

theorem fourth_mark35 (hs : Strict a b c)
    (hb : 32*a ≤ b) (hc : 9*L a b ≤ c)
    (hq : 8≤q) (hqa : 16*q≤a) (hN : a*b ≤ q^4)
    (hqE : q ≤ deficit a b c / b)
    (h : WordWindow31 a b c H M) (hm : 6*H ≤ b*q) :
    ExitTest30 a b c H (expected a b c-a) (3*H) M := by
  have ha := hs.first
  have hH := h.1
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm' := h.2.2.2.2.1
    unfold L at hm' ⊢
    omega
  have hρ : 0 < 3*H := by omega
  have ht : 4*q≤a := by omega
  have hq₀ : 0<q := by omega
  have hmax : expected a b c-a ≤ a*b := by have := expected_pos_lt_product hs;omega
  have hmin : 7*(a*b) ≤ 8*(expected a b c-a) := by
    have h₁ := deficit_scale32 (q:=10) hs (by omega)
    have h₂ := Nat.mul_le_mul_left a (by omega : 40 ≤ b)
    rw [Nat.mul_comm a 40] at h₂
    unfold deficit at h₁
    omega
  have hbudget : 8*((H+3*H)*(L a b-M)) ≤ 11*(b*(3*H)) := by
    have hw : 32*(L a b-M) ≤ 33*b := by unfold L;omega
    have h' := Nat.mul_le_mul_left H hw
    linarith only [h']
  have hh : 2048*H ≤ b*b := by
    have h₁ := Nat.mul_le_mul_left b (by omega : 512*q ≤ b)
    rw [← Nat.mul_assoc,Nat.mul_comm b 512,Nat.mul_assoc] at h₁
    omega
  have hr : 32*(3*H) ≤ a*b := by
    have h₁ := Nat.mul_le_mul_left b hqa
    rw [← Nat.mul_assoc,Nat.mul_comm b 16,Nat.mul_assoc,Nat.mul_comm b a] at h₁
    omega
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨L a b-M,3,q,a,(a:ℝ)*b,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' hb',ha'.le,?_,?_,fourth_test35 (by omega) (by omega)
      hq₀ hN ht hm hh hmin hmax hρ hr hbudget⟩
  · rw [full_box33 (n:=4) (by decide) hq₀ ht]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

theorem fourth_axis35 (hs : Strict a b c) (hc : 9*L a b ≤ c)
    (hq : 8≤q) (he : deficit a b c ≤ q*L a b)
    (h : WordWindow31 a b c H M) :
    4*H ≤ a*M ∧ 6*H ≤ 8*M*q := by
  let t := L a b
  let r := expected a b c
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 2 ≤ t ∧ b ≤ t := by unfold t L;omega
  have hc' : 2 ≤ c := by omega
  have hr : r ≤ c*(q+1) := by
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
    have h₀ := Nat.mul_le_mul_right H (by omega : 4*b≤c-t)
    have h₁ : r*M ≤ a*b*M := Nat.mul_le_mul_right M (expected_pos_lt_product hs).2.le
    linarith only [h₀,hslope,h₁]
  · have h₀ : 8*H < 9*(q+1)*M := by
      suffices hh : c*(8*H)<c*(9*(q+1)*M) from Nat.lt_of_mul_lt_mul_left hh
      have h₁ := Nat.mul_le_mul_right H (show 8*c≤9*(c-t) by omega)
      have h₂ := Nat.mul_le_mul_right M hr
      linarith only [h₁,hslope,h₂]
    have h₁ := Nat.mul_le_mul_right M hq
    linarith only [h₀,h₁,Nat.zero_le M]

theorem fourth_floor35 (hs : Strict a b c)
    (hb : 32*a ≤ b) (hc : 9*L a b ≤ c)
    (hq : 8≤q) (hqa : 16*q≤a) (hN : a*b ≤ q^4)
    (hqE : q ≤ deficit a b c / b) (he : deficit a b c ≤ q*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    b < 8*M := by
  by_contra! hM
  obtain ⟨h₁,h₂⟩ := fourth_axis35 hs hc hq he h
  have he' := h₂.trans (Nat.mul_le_mul_right q hM)
  exact genuine_plane33 hs hv ⟨a,M,3*H,le_rfl,by omega,le_rfl,by omega,
    fourth_mark35 hs hb hc hq hqa hN hqE h he'⟩

#print axioms fourth_endpoint35
#print axioms fourth_probability35
#print axioms fourth_gain35
#print axioms fourth_cost35
#print axioms fourth_test35
#print axioms fourth_mark35
#print axioms fourth_axis35
#print axioms fourth_floor35
end
end RectangularH3.FortyEight
