import VariableMixed37
import LongDegree37
import EdgeExit36

/-! At scale av, v=min(b,⌊aq/14⌋), the arbitrary-degree
    mixed exit eliminates small words at *every* width. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c q H M N ρ W n v : ℕ}

theorem area_gain37 {a b v q H N : ℝ} (hv : 0<v) (ha : 0<a) (hb : 0<b) (hq : 0<q)
    (hn : 16*((n:ℝ)+1) ≤ v) (hm : 192*((n:ℝ)+1)*H ≤ b*q)
    (hq' : 3*(a*v) ≤ 4*q^(n+1))
    (hN : 3*(a*v) ≤ 4*N) (hN' : N ≤ a*b) :
    1/2 ≤ ((1-q^n/q^(n+1)*((n:ℝ)+1)*(H/b))*min (q^(n+1)) N -
      ((n:ℝ)+1)*(N/b)) / (a*v) := by
  have h₁ : q^n/q^(n+1) = 1/q := by rw [pow_succ];field_simp
  have h₂ : 1/q*((n:ℝ)+1)*(H/b) ≤ 1/192 := by
    field_simp
    linarith only [hm]
  have h₃ : (3/4)*(a*v) ≤ min (q^(n+1)) N :=
    le_min (by linarith only [hq']) (by linarith only [hN])
  have h₄ : N/b ≤ a := (div_le_iff₀ hb).mpr hN'
  rw [h₁,le_div_iff₀ (mul_pos ha hv)]
  have h₅ := mul_le_mul (show (191:ℝ)/192 ≤ 1-1/q*((n:ℝ)+1)*(H/b) by linarith only [h₂])
    h₃ (by positivity) (by linarith only [h₂])
  linarith only [h₅,mul_le_mul_of_nonneg_left hn ha.le,mul_pos ha hv,
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (n:ℝ)+1)]

theorem area_cost37 {a b v n H : ℝ} (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hh : 512*n*H ≤ b*v) : a*n*(H/b)/(a*v) ≤ 1/512 := by
  field_simp
  linarith only [hh]

theorem area_test37 (hv : 0<v) (ha : 0<a) (hb : 0<b) (hn : 0 < n)
    (hn₁ : (n+1)*(n+1) ≤ b) (hn₂ : 16*(n+1) ≤ v)
    (hq : 0 < q) (hq' : 3*(a*v) ≤ 4*q^(n+1)) (hq'' : (n+1)*q≤a)
    (hm : 192*(n+1)*H≤b*q) (hh : 512*(n+1)*H≤b*v)
    (hN : 3*(a*v) ≤ 4*N) (hN' : N≤a*b)
    (hr : 0<ρ) (hr' : 8*3^(n+1)*ρ ≤ a*v) (hW : 3*W ≤ 8*(b*ρ)) :
    PointTest n b q a H N ρ ((a:ℝ)*v) a W := by
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hr₀ : 0 < (ρ:ℝ) := by exact_mod_cast hr
  unfold PointTest
  apply variable_endpoint37 (by omega) (variable_probability37 hb hn₁)
  · rw [full_box33 (n:=n) hn hq ((Nat.mul_le_mul_right q (Nat.le_succ n)).trans hq''),
      full_box33 (n:=n+1) (by omega) hq hq'']
    unfold gain
    simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact area_gain37 (n:=n) (q:=(q:ℝ)) (H:=(H:ℝ)) (N:=(N:ℝ)) hv' ha' hb' (by exact_mod_cast hq) (by exact_mod_cast hn₂)
      (by exact_mod_cast hm) (by exact_mod_cast hq') (by exact_mod_cast hN) (by exact_mod_cast hN')
  · unfold cost
    exact area_cost37 hv' ha' hb' (by exact_mod_cast hh)
  · exact div_pos hr₀ (mul_pos ha' hv')
  · have h : (8:ℝ)*3^(n+1)*ρ ≤ (a:ℝ)*v := by exact_mod_cast hr'
    apply (div_le_div_iff₀ (mul_pos ha' hv') (by positivity)).mpr
    linarith only [h]
  · have h : (3:ℝ)*W ≤ 8*((b:ℝ)*ρ) := by exact_mod_cast hW
    apply (div_le_iff₀ (mul_pos hb' hr₀)).mpr
    linarith only [h]

theorem area_mark37 (hs : Strict a b c) (hva : a≤v) (hvb : v≤b)
    (hc : 7*L a b ≤ c)
    (hn : 0<n) (hnb : (n+1)*(n+1) ≤ b) (hnq : (n+1)*q≤a)
    (hρq : 3^(n+1)*q ≤ 8*(n+1)*a)
    (hq : 16≤q) (hqa : 16*q≤a) (hN : 3*(a*v) ≤ 4*q^(n+1))
    (hqE : q ≤ deficit a b c / b)
    (h : WordWindow31 a b c H M) (hm : 192*(n+1)*H ≤ v*q) :
    ExitTest30 a b c H (expected a b c-8*q) (3*H) M := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hH := h.1
  have hL : a+b ≤ L a b-M+M+2 := by
    have hm' := h.2.2.2.2.1
    unfold L at hm' ⊢
    omega
  have hρ : 0 < 3*H := by omega
  have ht : 16*(n+1)≤v := (Nat.mul_le_mul_right (n+1) hq).trans (by rw [Nat.mul_comm];exact hnq.trans hva)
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
  have hh : 512*(n+1)*H ≤ b*v := by
    have h₁ := Nat.mul_le_mul_left v (by omega : 16*q ≤ b)
    linarith only [h₁,hm,Nat.zero_le (v*q)]
  have hr : 8*3^(n+1)*(3*H) ≤ a*v := by
    have hx := Nat.mul_le_mul_left (3^(n+1)) hm
    have hy := Nat.mul_le_mul_right v hρq
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+1)
    linarith only [hx,hy]
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hmt := hm.trans (Nat.mul_le_mul_right q hvb)
  have hmn := le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left a hvb)) hmin
  refine ⟨L a b-M,n,q,a,(a:ℝ)*v,a,hρ,hL,hqE,le_rfl,
    mul_pos ha' hv',ha'.le,?_,?_,area_test37 (by omega) (by omega) (by omega) hn hnb ht
      hq₀ hN hnq hmt hh hmn hmax hρ hr hbudget⟩
  · rw [full_box33 (n:=n+1) (by omega) hq₀ hnq]
    exact pow_pos hq₀ _
  · intro j
    have hr' := expected_pos_lt_product hs
    have he : deficit a b c < a*b := by unfold deficit;omega
    exact_mod_cast quota_bound (by omega : 0 < b) he j

theorem scale_floor37 (hs : Strict a b c)
    (hc : 7*L a b ≤ c) (hq : 16≤q) (hqa : 16*q≤a)
    (hva : a≤v) (hvb : v≤b) (hsize : 14*v ≤ a*q)
    (hqE : q ≤ deficit a b c / b) (he : deficit a b c ≤ (q+1)*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    v*q < 192*degree37 q v*H ∧ v < 384*degree37 q v*M := by
  let d := degree37 q v
  have hb := hs.ordered₁
  obtain ⟨hd,hd₂,hd₃,hd₄,hd₅⟩ := degree_bounds37 hq hqa hva le_rfl hsize
  have hM := (edge_mixed_axis36 hs (by omega) hq he h).2
  have hH : v*q < 192*d*H := by
    by_contra! hn
    let n := d-1
    have h₀ : n+1=degree37 q v := by unfold n d;omega
    have he' : ExitTest30 a b c H (expected a b c-8*q) (3*H) M := by
      unfold d at hn
      rw [← h₀] at hd₂ hd₃ hd₄ hd₅ hn
      exact area_mark37 hs hva hvb hc (by unfold n d;omega) (hd₂.trans hvb) hd₃ hd₄
        hq hqa hd₅ hqE h hn
    have h₁ : H≤b*q := by
      have hg := Nat.le_mul_of_pos_left H (by unfold d;omega : 0 < 192*d)
      exact hg.trans (hn.trans (Nat.mul_le_mul_right q hvb))
    let m := min M (b-8*q)
    have hm : H+3*H ≤ 8*q*m := by
      unfold m
      rcases le_total M (b-8*q) with h|h
      · rw [min_eq_left h]
        linarith only [hM]
      · rw [min_eq_right h]
        have h₂ := Nat.mul_le_mul_left q (show b ≤ 2*(b-8*q) by omega)
        linarith only [h₁,h₂]
    exact genuine_plane33 hs hv ⟨8*q,m,3*H,by omega,by unfold m;omega,min_le_left _ _,hm,he'⟩
  refine ⟨hH,?_⟩
  suffices hh : v*q < (384*degree37 q v*M)*q from Nat.lt_of_mul_lt_mul_right hh
  have h₀ := Nat.mul_le_mul_left (192*d) hM
  unfold d at h₀ hH
  linarith only [h₀,hH]

def freeWidth37 (a b q : ℕ) := min b (a*q/14)

theorem arbitrary_width37 (hs : Strict a b c) (hc : 15*L a b ≤ c)
    (he : 16*L a b ≤ deficit a b c)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    let q := deficit a b c / L a b
    let v := freeWidth37 a b q
    v*q < 192*degree37 q v*H ∧ v < 384*degree37 q v*M := by
  let q := deficit a b c / L a b
  let v := freeWidth37 a b q
  have ha := hs.first
  have hb := hs.ordered₁
  have ht : 0 < L a b ∧ b≤L a b := by unfold L;omega
  have hq : 16 ≤ q := (Nat.le_div_iff_mul_le ht.1).mpr he
  have hE : q*L a b ≤ deficit a b c := Nat.div_mul_le_self _ _
  have h₁ := (Nat.mul_le_mul_left q ht.2).trans hE
  have hqa : 16*q ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 16 h₁).trans (deficit_scale32 hs (by omega))
  have hv₁ : a≤v := le_min hb ((Nat.le_div_iff_mul_le (by decide : 0<14)).mpr
    (Nat.mul_le_mul_left a (by omega)))
  have hv₂ : v≤b := min_le_left _ _
  have hv₃ : 14*v≤a*q := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0<14)).mp (min_le_right b (a*q/14))
  have h₂ : deficit a b c ≤ (q+1)*L a b := by
    exact ((Nat.div_lt_iff_lt_mul ht.1).mp (by unfold q;omega)).le
  exact scale_floor37 hs (by omega) hq hqa hv₁ hv₂ hv₃
    ((Nat.le_div_iff_mul_le (by omega : 0<b)).mpr h₁) h₂ hv h

#print axioms area_gain37
#print axioms area_cost37
#print axioms area_test37
#print axioms area_mark37
#print axioms scale_floor37
#print axioms arbitrary_width37
end
end RectangularH3.FortyEight
