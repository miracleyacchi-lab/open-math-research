import AllScaleFloor37
import TightFour38
import TightSix38

/-! Scaling the number of chosen arms as well as their order. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c H M q : ℕ}

theorem scaled_count38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (he : deficit a b c ≤ (q+1)*L a b)
    (h : WordWindow31 a b c H M) (hh : 8*H ≤ q*q) :
    ∃ m, m≤M ∧ m≤q ∧ H≤2*q*m := by
  rcases le_total M q with hm|hm
  · exact ⟨M,le_rfl,hm,by linarith only [(edge_mixed_axis36 hs hc hq he h).2]⟩
  · exact ⟨q,hm,le_rfl,by linarith only [hh,Nat.zero_le H]⟩

theorem scaled_first38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c) (he : deficit a b c ≤ (q+1)*L a b) (has : a≤17*q)
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    q*q < 8*H := by
  by_contra! hn
  have ha := hs.first
  have hb := hs.ordered₁
  have hH := h.1
  obtain ⟨m,hM,hm,hhm⟩ := scaled_count38 hs hc hq he h hn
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
  have hex : ∃ p ρ : ℕ, p≤a ∧ p+m≤b ∧ H+ρ≤p*m ∧ 0<ρ ∧
      (240*ρ ≤ a*v ∧ (H+ρ)*(L a b-M) ≤ 3*(b*ρ) ∨
       480*ρ ≤ a*v ∧ 3*((H+ρ)*(L a b-M)) ≤ 10*(b*ρ)) := by
    by_cases hs' : 6*q ≤ a
    · refine ⟨6*q,2*H,hs',by omega,by linarith only [hhm],by omega,Or.inl ⟨by omega,?_⟩⟩
      have hh := Nat.mul_le_mul_left H (show L a b-M ≤ 2*b by unfold L;omega)
      linarith only [hh]
    · refine ⟨4*q,H,hqa,by omega,by linarith only [hhm],hH,Or.inr ⟨by omega,?_⟩⟩
      have hh := Nat.mul_le_mul_left H (show 3*(L a b-M) ≤ 5*b by unfold L;omega)
      linarith only [hh]
  obtain ⟨p,ρ,hp,hpb,hpr,hρ,hbudget⟩ := hex
  refine genuine_plane33 hs hu ⟨p,m,ρ,hp,hpb,hM,hpr,?_⟩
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
    have h₁ := Nat.mul_le_mul (by omega : 15*q ≤ 2*b) hv
    linarith only [hn,h₁,Nat.zero_le (q*q)]
  have hqv : 60*H ≤ b*q := by
    have h₁ := Nat.mul_le_mul_right q (show 15*q≤2*b by omega)
    linarith only [h₁,hn]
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

theorem scaled_middle38 (hs : Strict a b c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b) (has : 17*q≤a) (haq : a≤q^3)
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    q*q < 8*H := by
  by_contra! hn
  have hc := horizon36 hs (by omega : 16 ≤ q+1) (by omega) he
  have hb := hs.ordered₁
  have hH := h.1
  obtain ⟨m,hM,hm,hhm⟩ := scaled_count38 hs (by omega) hq he h hn
  refine genuine_plane33 hs hu ⟨10*q,m,4*H,by omega,by omega,hM,by linarith only [hhm],?_⟩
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
  have hlow : 289*(q*q) ≤ a*a := by
    have h₁ := Nat.mul_le_mul has has
    linarith only [h₁]
  have hh : 2304*H ≤ b*a := by
    have h₁ := Nat.mul_le_mul_right a hb
    omega
  have hr : 578*(4*H) ≤ a*a := by omega
  have hqv : 120*H ≤ b*q := by
    have h₁ := Nat.mul_le_mul_right q (show 15*q≤b by omega)
    linarith only [h₁,hn]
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

theorem scaled_order38 (hq : 16≤q) (s : ℕ) :
    24*order37 (s+1)*q ≤ q^(s+3) := by
  induction s with
  | zero =>
    have h := Nat.mul_le_mul_right q (Nat.mul_le_mul hq hq)
    change 192*q ≤ q^3
    linarith only [h,Nat.zero_le q]
  | succ s ih =>
    rw [order_step37 (s+1),show s+1+3=s+3+1 by omega,pow_succ]
    have h₁ := Nat.mul_le_mul ih hq
    have h₂ := Nat.mul_le_mul_right q (show 6≤order37 (s+1) by unfold order37;omega)
    linarith only [h₁,h₂,Nat.zero_le q]

theorem scaled_degree38 (hq : 16≤q) (ha : q^3≤a) :
    24*degree37 q a*q ≤ a := by
  let s := index37 q a
  change 24*order37 s*q ≤ a
  have hmin : ∀ k<s, q^(k+3)<a := by
    intro k hk
    unfold s index37 at hk
    rw [dif_pos hq] at hk
    exact Nat.lt_of_not_ge (Nat.find_min (degree_exists37 hq a) hk)
  cases hx : s with
  | zero =>
    change 144*q≤a
    have h := Nat.mul_le_mul_right q (Nat.mul_le_mul hq hq)
    linarith only [h,ha,Nat.zero_le q]
  | succ k => exact (scaled_order38 hq k).trans (hmin k (by omega)).le

theorem quadratic_floor38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b)
    (hu : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    q*q < 8*H ∧ q < 16*M := by
  have hH : q*q < 8*H := by
    rcases le_total a (17*q) with ha|ha
    · exact scaled_first38 hs hc hq hlo he ha hu h
    rcases le_total a (q^3) with h₀|h₀
    · exact scaled_middle38 hs hq hlo he ha h₀ hu h
    have h₁ := (all_scale_floor37 hs hc hq hlo he hu h).1
    have h₂ := Nat.mul_le_mul_right q (scaled_degree38 hq h₀)
    suffices h₃ : (24*degree37 q a)*(q*q)<(24*degree37 q a)*(8*H) from
      Nat.lt_of_mul_lt_mul_left h₃
    linarith only [h₁,h₂]
  refine ⟨hH,?_⟩
  suffices hh : q*q < 16*M*q from Nat.lt_of_mul_lt_mul_right hh
  linarith only [hH,(edge_mixed_axis36 hs hc hq he h).2]

theorem true_quadratic38 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (he : 16*L a b ≤ deficit a b c) (hf : ¬SpanAt a b c) :
    let q := deficit a b c / L a b
    ∃ H M, GenuineMax33 a b c H M ∧ SharpWindow33 a b c H M ∧
      q*q < 8*H ∧ q < 16*M := by
  intro q
  have ht : 0<L a b := by have := hs.first;unfold L;omega
  have hq : 16≤q := (Nat.le_div_iff_mul_le ht).mpr he
  have h₁ : deficit a b c < (q+1)*L a b := (Nat.div_lt_iff_lt_mul ht).mp (by unfold q;omega)
  obtain ⟨H,M,hu,h,_⟩ := all_depths33 hs (by omega) hf
  exact ⟨H,M,hu,h,quadratic_floor38 hs hc hq (Nat.div_mul_le_self _ _) h₁.le hu h.1⟩

#print axioms scaled_count38
#print axioms scaled_first38
#print axioms scaled_middle38
#print axioms scaled_order38
#print axioms scaled_degree38
#print axioms quadratic_floor38
#print axioms true_quadratic38
end
end RectangularH3.FortyEight
