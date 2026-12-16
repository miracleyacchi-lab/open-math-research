import EdgeExit36

/-! Eliminate actual maximal words H≤2q in the short-scale sector.
Two choices of (p,ρ) pay for long-axis imbalance without any b ceiling. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W v : ℕ}


theorem tight_endpoint38 {p T A ρ U : ℝ}
    (hp : 9/10 ≤ p) (hT : 13/20 ≤ T) (hA : A ≤ 1/112)
    (hr : 0 < ρ) (hU : ρ ≤ 1/240 ∧ U ≤ 3 ∨ ρ ≤ 1/480 ∧ U ≤ 10/3) :
    MixedTest 4 p T A ρ U := by
  rcases hU with ⟨hr',h₁⟩|⟨hr',h₁⟩
  · refine ⟨by decide,hr,1/5,9/10,13/20,1/112,1/240,3,?_,?_,?_,hp,?_,hT,hA,hr',h₁,?_,?_⟩ <;>
      norm_num
  · refine ⟨by decide,hr,1/5,9/10,13/20,1/112,1/480,10/3,?_,?_,?_,hp,?_,hT,hA,hr',h₁,?_,?_⟩ <;>
      norm_num

theorem tight_gain38 {a b v q H N : ℝ} (ha : 0<a) (hb : 0<b) (hv : 120≤v) (hq : 0<q)
    (hm : 60*H ≤ b*q) (hq' : 3*(a*v) ≤ 4*q^4)
    (hN : 37*(a*v) ≤ 50*N) (hN' : N ≤ a*b) :
    13/20 ≤ ((1 - (q^3 / q^4)*4*(H/b)) * min (q^4) N - 4*(N/b)) / (a*v) := by
  have hv' : 0<v := by linarith
  have h₁ : q^3 / q^4 = 1/q := by field_simp
  have h₂ : 1/q*4*(H/b) ≤ 1/15 := by
    field_simp
    linarith only [hm]
  have h₃ : (37/50)*(a*v) ≤ min (q^4) N :=
    le_min (by linarith only [hq',mul_pos ha hv']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb).mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hv')]
  have h₅ := mul_le_mul (show (14:ℝ)/15 ≤ 1-1/q*4*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,h₄,mul_le_mul_of_nonneg_left hv ha.le,ha]

theorem tight_cost38 {a b v H : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hh : 448*H ≤ b*v) : a*4*(H/b)/(a*v) ≤ 1/112 := by
  field_simp
  linarith only [hh]

theorem tight_test38 (ha : 0<a) (hb : 120≤b) (hv : 120≤v)
    (hq : 0 < q) (hq' : 3*(a*v) ≤ 4*q^4) (hq'' : 4*q≤a)
    (hm : 60*H≤b*q) (hh : 448*H≤b*v)
    (hN : 37*(a*v) ≤ 50*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hW : 240*ρ ≤ a*v ∧ W ≤ 3*(b*ρ) ∨ 480*ρ ≤ a*v ∧ 3*W ≤ 10*(b*ρ)) :
    PointTest 3 b q a H N ρ ((a:ℝ)*v) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply tight_endpoint38 (fourth_probability35 (by omega : 60 ≤ b))
  · unfold gain
    rw [full_box33 (n:=3) (by decide) hq (by omega),
      full_box33 (n:=4) (by decide) hq hq'']
    norm_num only [Nat.cast_pow,Nat.cast_ofNat,Nat.reduceAdd]
    exact tight_gain38 ha' hb' (by exact_mod_cast hv) (by exact_mod_cast hq)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd]
    exact tight_cost38 ha' hb' hv' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hv')

  · rcases hW with ⟨hr',h₁⟩|⟨hr',h₁⟩
    · left
      have h : (240:ℝ)*ρ ≤ (a:ℝ)*v := by exact_mod_cast hr'
      have h' : (W:ℝ) ≤ 3*((b:ℝ)*ρ) := by exact_mod_cast h₁
      rw [div_le_iff₀ (mul_pos ha' hv'),div_le_iff₀ (mul_pos hb' hr₀)]
      constructor <;> linarith only [h,h']
    · right
      have h : (480:ℝ)*ρ ≤ (a:ℝ)*v := by exact_mod_cast hr'
      have h' : (3:ℝ)*W ≤ 10*((b:ℝ)*ρ) := by exact_mod_cast h₁
      rw [div_le_iff₀ (mul_pos ha' hv'),div_le_iff₀ (mul_pos hb' hr₀)]
      constructor <;> linarith only [h,h']

theorem tight_pair38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c) :
    4*q≤a ∧ 31*q≤2*(a+b) ∧ 60*(q*q)≤a*b := by
  have ha := hs.first
  have hb := hs.ordered₁
  have h₁ := (Nat.mul_le_mul_left q (show b≤L a b by unfold L;omega)).trans hlo
  have h₂ := (Nat.mul_le_mul_left 4 hlo).trans (deficit_scale32 hs (by omega))
  have hqa : 4*q≤a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4 h₁).trans (deficit_scale32 hs (by omega))
  have h₃ : 4*(a*b)≤(a+b)*(a+b) := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hb
    rw [hx]
    linarith only [Nat.zero_le (x*x)]
  have h₄ := Nat.mul_le_mul_left q (show a+b ≤ L a b+2 by unfold L;omega)
  have h₅ : 31*q≤2*(a+b) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<a+b)
    have h₆ := Nat.mul_le_mul_left q (show 64≤a+b by omega)
    linarith only [h₂,h₃,h₄,h₆]
  have h₆ := Nat.mul_le_mul_left q (show 15*q ≤ L a b by unfold L;omega)
  exact ⟨hqa,h₅,by linarith only [h₂,h₆]⟩

theorem tight_first38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c) (has : a≤17*q)
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    2*q < H := by
  by_contra! hn
  have ha := hs.first
  have hb := hs.ordered₁
  have hH := h.1
  have hM := h.2.2.1
  obtain ⟨hqa,hqab,hab⟩ := tight_pair38 hs hc hq hlo
  let v := min b (16*q)
  have hv : 15*q≤2*v := by unfold v;omega
  have hvb : v ≤ b := min_le_left _ _
  have harea : 60*(q*q)≤a*v := by
    unfold v
    rcases le_total b (16*q) with hl|hl
    · rwa [min_eq_left hl]
    · rw [min_eq_right hl]
      linarith only [Nat.mul_le_mul_right q hqa,Nat.zero_le (q*q)]
  have hbox : 3*(a*v) ≤ 4*q^4 := by
    have h₁ := Nat.mul_le_mul has (show v≤16*q from min_le_right _ _)
    have h₂ := Nat.mul_le_mul_left (q*q) (Nat.mul_le_mul hq hq)
    linarith only [h₁,h₂,Nat.zero_le (q*q)]
  have hex : ∃ p ρ : ℕ, p≤a ∧ p+1≤b ∧ H+ρ≤p ∧ 0<ρ ∧
      (240*ρ ≤ a*v ∧ (H+ρ)*(L a b-M) ≤ 3*(b*ρ) ∨
       480*ρ ≤ a*v ∧ 3*((H+ρ)*(L a b-M)) ≤ 10*(b*ρ)) := by
    have h' := Nat.mul_le_mul_right q hq
    by_cases hs' : 6*q ≤ a
    · refine ⟨6*q,2*H,hs',by omega,by omega,by omega,Or.inl ⟨by omega,?_⟩⟩
      have hh := Nat.mul_le_mul_left H (show L a b-M ≤ 2*b by unfold L;omega)
      linarith only [hh]
    · refine ⟨4*q,H,hqa,by omega,by omega,hH,Or.inr ⟨by omega,?_⟩⟩
      have hh := Nat.mul_le_mul_left H (show 3*(L a b-M) ≤ 5*b by unfold L;omega)
      linarith only [hh]
  obtain ⟨p,ρ,hp,hpb,hpr,hρ,hbudget⟩ := hex
  refine genuine_plane33 hs hu ⟨p,1,ρ,hp,hpb,hM,by simpa using hpr,?_⟩
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm' := h.2.2.2.2.1
    unfold L at hm' ⊢
    omega
  have hq₀ : 0<q := by omega
  have hmax : expected a b c-p ≤ a*b := by have := expected_pos_lt_product hs;omega
  have hmin : 37*(a*b) ≤ 50*(expected a b c-p) := by
    have h₁ := deficit_scale32 (q:=4) hs (by omega)
    have h₂ := Nat.mul_le_mul_left a (by omega : 100 ≤ b)
    rw [Nat.mul_comm a 100] at h₂
    unfold deficit at h₁
    omega
  have hh : 448*H ≤ b*v := by
    have h₁ := Nat.mul_le_mul (by omega : 120 ≤ b) hv
    linarith only [hn,h₁,Nat.zero_le q]
  have hqv : 60*H ≤ b*q := by
    have h₁ := Nat.mul_le_mul_right q (show 120≤b by omega)
    omega
  have hmn := le_trans (Nat.mul_le_mul_left 37 (Nat.mul_le_mul_left a hvb)) hmin
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hqE := (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr
    ((Nat.mul_le_mul_left q (show b≤L a b by unfold L;omega)).trans hlo)
  refine ⟨L a b-M,3,q,a,(a:ℝ)*v,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' hv',ha'.le,?_,?_,tight_test38 (by omega) (by omega) (by omega)
      hq₀ hbox hqa hqv hh hmn hmax hρ hbudget⟩
  · rw [full_box33 (n:=4) (by decide) hq₀ hqa]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

#print axioms tight_endpoint38
#print axioms tight_gain38
#print axioms tight_cost38
#print axioms tight_test38
#print axioms tight_pair38
#print axioms tight_first38
end
end RectangularH3.FortyEight
