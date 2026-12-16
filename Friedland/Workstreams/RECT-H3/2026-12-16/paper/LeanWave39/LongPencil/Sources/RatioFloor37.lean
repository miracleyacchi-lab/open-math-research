import EdgeExit36

/-! A fourth-order test normalized at a genuinely smaller scale av.
    No old labels are thrown away; their exact charge is controlled by N/b. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W v : ℕ}

theorem quartic_endpoint37 {p T A ρ U : ℝ}
    (hp : 9/10 ≤ p) (hT : 3/5 ≤ T) (hA : A ≤ 1/256)
    (hr : 0 < ρ) (hr' : ρ ≤ 1/1024) (hU : U ≤ 4) :
    MixedTest 4 p T A ρ U := by
  refine ⟨by decide,hr,1/8,9/10,3/5,1/256,1/1024,4,?_,?_,?_,hp,?_,hT,hA,hr',hU,?_,?_⟩ <;>
    norm_num

theorem quartic_gain37 {a b v q H N : ℝ} (ha : 0<a) (hb : 0<b) (hv : 64≤v) (hq : 0<q)
    (hm : 128*H ≤ b*q) (hq' : 3*(a*v) ≤ 4*q^4)
    (hN : 7*(a*v) ≤ 10*N) (hN' : N ≤ a*b) :
    3/5 ≤ ((1 - (q^3 / q^4)*4*(H/b)) * min (q^4) N - 4*(N/b)) / (a*v) := by
  have hv' : 0<v := by linarith
  have h₁ : q^3 / q^4 = 1/q := by field_simp
  have h₂ : 1/q*4*(H/b) ≤ 1/32 := by
    field_simp
    linarith only [hm]
  have h₃ : (7/10)*(a*v) ≤ min (q^4) N :=
    le_min (by linarith only [hq',mul_pos ha hv']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb).mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hv')]
  have h₅ := mul_le_mul (show (31:ℝ)/32 ≤ 1-1/q*4*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,h₄,mul_le_mul_of_nonneg_left hv ha.le,ha]

theorem quartic_cost37 {a b v H : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hh : 1024*H ≤ b*v) : a*4*(H/b)/(a*v) ≤ 1/256 := by
  field_simp
  linarith only [hh]

theorem quartic_test37 (ha : 0<a) (hb : 64≤b) (hv : 64≤v)
    (hq : 0 < q) (hq' : 3*(a*v) ≤ 4*q^4) (hq'' : 4*q≤a)
    (hm : 128*H≤b*q) (hh : 1024*H≤b*v)
    (hN : 7*(a*v) ≤ 10*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hr' : 1024*ρ ≤ a*v) (hW : W ≤ 4*(b*ρ)) :
    PointTest 3 b q a H N ρ ((a:ℝ)*v) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply quartic_endpoint37 (fourth_probability35 (by omega : 60 ≤ b))
  · unfold gain
    rw [full_box33 (n:=3) (by decide) hq (by omega),
      full_box33 (n:=4) (by decide) hq hq'']
    norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.reduceAdd]
    exact quartic_gain37 ha' hb' (by exact_mod_cast hv) (by exact_mod_cast hq)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
    exact quartic_cost37 ha' hb' hv' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hv')
  · have h : (1024:ℝ)*ρ ≤ (a:ℝ)*v := by exact_mod_cast hr'
    apply (div_le_iff₀ (mul_pos ha' hv')).mpr
    linarith only [h]
  · have h : (W:ℝ) ≤ 4*((b:ℝ)*ρ) := by exact_mod_cast hW
    apply (div_le_iff₀ (mul_pos hb' hr₀)).mpr
    linarith only [h]

theorem quartic_mark37 (hs : Strict a b c)
    (hc : 3*L a b ≤ c)
    (hv : 64≤v) (hvb : v≤b) (hq : 16≤q) (hqa : 4*q≤a) (hN : 3*(a*v) ≤ 4*q^4)
    (hqE : q ≤ deficit a b c / b)
    (h : WordWindow31 a b c H M) (hm : 256*H ≤ v*q) :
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
  have hbudget : (H+H)*(L a b-M) ≤ 4*(b*H) := by
    have hw : L a b-M ≤ 2*b := by unfold L;omega
    have h' := Nat.mul_le_mul_left H hw
    linarith only [h']
  have hh : 1024*H ≤ b*v := by
    have h₁ := Nat.mul_le_mul_left v (by omega : 4*q ≤ b)
    linarith only [hm,h₁]
  have hr : 1024*H ≤ a*v := by
    have h₁ := Nat.mul_le_mul_left v hqa
    linarith only [hm,h₁]
  have hqv : 128*H ≤ b*q := by
    have h₁ := Nat.mul_le_mul_right q hvb
    omega
  have hmn := le_trans (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left a hvb)) hmin
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  refine ⟨L a b-M,3,q,a,(a:ℝ)*v,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' hv',ha'.le,?_,?_,quartic_test37 (by omega) (by omega) hv
      hq₀ hN ht hqv hh hmn hmax hρ hr hbudget⟩
  · rw [full_box33 (n:=4) (by decide) hq₀ ht]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

theorem ratio_floor37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b)
    (hv : 64≤v) (hvb : v≤b) (hN : 3*(a*v) ≤ 4*q^4)
    (hw : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    v*q < 256*H ∧ v < 512*M := by
  have ha := hs.first
  have hb := hs.ordered₁
  have h₁ := (Nat.mul_le_mul_left q (show b≤L a b by unfold L;omega)).trans hlo
  have h₂ := (Nat.mul_le_mul_left 4 hlo).trans (deficit_scale32 hs (by omega))
  have hqa : 4*q≤a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4 h₁).trans (deficit_scale32 hs (by omega))
  have hpad : 6*q≤b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<a)
    have h₃ := Nat.mul_le_mul_left q (show 3*a≤2*L a b by unfold L;omega)
    linarith only [h₂,h₃]
  have hM := (edge_mixed_axis36 hs hc hq he h).2
  have hH : v*q < 256*H := by
    by_contra! hn
    have he' := quartic_mark37 hs hc hv hvb hq hqa hN
      ((Nat.le_div_iff_mul_le (by omega : 0<b)).mpr h₁) h hn
    let m := min M (b-4*q)
    have hm : H+H ≤ 4*q*m := by
      unfold m
      rcases le_total M (b-4*q) with h|h
      · rw [min_eq_left h]
        linarith only [hM]
      · rw [min_eq_right h]
        have h₀ := Nat.mul_le_mul_left q (show v ≤ 3*(b-4*q) by omega)
        linarith only [h₀,hn,Nat.zero_le H,Nat.zero_le (q*(b-4*q))]
    exact genuine_plane33 hs hw ⟨4*q,m,H,by omega,by unfold m;omega,min_le_left _ _,hm,he'⟩
  refine ⟨hH,?_⟩
  suffices hh : v*q < (512*M)*q from Nat.lt_of_mul_lt_mul_right hh
  linarith only [hH,hM]

theorem short_ratio37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b) (ha : a ≤ 17*q)
    (hw : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    a*q < 256*H ∧ a < 512*M := by
  have hb := hs.ordered₁
  have h₁ := (Nat.mul_le_mul_left q (show b≤L a b by unfold L;have := hs.first;omega)).trans hlo
  have hqa : 4*q≤a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<b from lt_of_lt_of_le (by decide : 0<4)
      (hs.first.trans hb))
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4 h₁).trans (deficit_scale32 hs (by omega))
  have hN : 3*(a*a) ≤ 4*q^4 := by
    have h₂ := Nat.mul_le_mul ha ha
    have h₃ := Nat.mul_le_mul_left (q*q) (Nat.mul_le_mul hq hq)
    linarith only [h₂,h₃,Nat.zero_le (q*q)]
  exact ratio_floor37 hs hc hq hlo he (by omega) hb hN hw h

#print axioms quartic_endpoint37
#print axioms quartic_gain37
#print axioms quartic_cost37
#print axioms quartic_test37
#print axioms quartic_mark37
#print axioms ratio_floor37
#print axioms short_ratio37
end
end RectangularH3.FortyEight
