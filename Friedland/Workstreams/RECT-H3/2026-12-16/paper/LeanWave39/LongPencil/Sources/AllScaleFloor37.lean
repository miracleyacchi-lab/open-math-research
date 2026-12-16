import ScaleFloor37
import RatioFloor37

/-! On c≥3L, E≥16L, no restriction on b or on a is required for
    the lower bounds below. An explicit integer cutoff rules out the
    spurious one-contact scalar solution on the actual word. -/
namespace RectangularH3.FortyEight
noncomputable section
variable {a b c H M q s m v : ℕ}

theorem contact_scale37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M)
    (hva : a≤v) (hvb : v≤b) (hsize : 14*v≤a*q) :
    v*q < 192*degree37 q v*H ∧ v < 384*degree37 q v*M := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hqE' := (Nat.mul_le_mul_left q (show b≤L a b by unfold L;omega)).trans hlo
  by_cases hsmall : a ≤ 17*q
  · have hqa : 4*q≤a := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<b)
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 4 hqE').trans (deficit_scale32 hs (by omega))
    have hN : 3*(a*v) ≤ 4*q^4 := by
      have h₁ := Nat.mul_le_mul_left a hsize
      have h₂ := Nat.mul_le_mul_right q (Nat.mul_le_mul hsmall hsmall)
      have h₃ := Nat.mul_le_mul_right (q*q*q) hq
      linarith only [h₁,h₂,h₃,Nat.zero_le (q*q*q)]
    obtain ⟨h₁,h₂⟩ := ratio_floor37 hs hc hq hlo he (by omega) hvb hN hv h
    have hd : 6 ≤ degree37 q v := by unfold degree37 order37;omega
    exact ⟨h₁.trans_le (Nat.mul_le_mul_right H (by omega)),
      h₂.trans_le (Nat.mul_le_mul_right M (by omega))⟩
  have hqa : 16*(q+1)≤a := by omega
  have hc' := horizon36 hs (by omega : 16≤q+1) hqa he
  have hqE : q ≤ deficit a b c / b :=
    (Nat.le_div_iff_mul_le (by omega : 0<b)).mpr hqE'
  exact scale_floor37 hs hc' hq (by omega) hva hvb hsize hqE he hv h

theorem full_width_floor37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    let v := freeWidth37 a b q
    v*q < 192*degree37 q v*H ∧ v < 384*degree37 q v*M := by
  let v := freeWidth37 a b q
  have h₁ : a≤v := le_min hs.ordered₁ ((Nat.le_div_iff_mul_le (by decide : 0<14)).mpr
    (Nat.mul_le_mul_left a (by omega)))
  have h₂ : v≤b := min_le_left _ _
  have h₃ : 14*v≤a*q := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0<14)).mp (min_le_right b (a*q/14))
  exact contact_scale37 hs hc hq hlo he hv h h₁ h₂ h₃

theorem all_scale_floor37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    a*q < 192*degree37 q a*H ∧ a < 384*degree37 q a*M := by
  apply contact_scale37 hs hc hq hlo he hv h le_rfl hs.ordered₁
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left a (by omega)

theorem arbitrary_floor37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (he : 16*L a b ≤ deficit a b c)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    let q := deficit a b c / L a b
    a*q < 192*degree37 q a*H ∧ a < 384*degree37 q a*M := by
  let q := deficit a b c / L a b
  have ht : 0<L a b := by have := hs.first;unfold L;omega
  have hq : 16≤q := (Nat.le_div_iff_mul_le ht).mpr he
  have h₁ : deficit a b c < (q+1)*L a b := (Nat.div_lt_iff_lt_mul ht).mp (by unfold q;omega)
  exact all_scale_floor37 hs hc hq (Nat.div_mul_le_self _ _) h₁.le hv h

theorem order_own37 (hq : 16≤q) (s : ℕ) :
    384*order37 (s+1) ≤ q^(s+3) := by
  induction s with
  | zero =>
    have h := Nat.mul_le_mul (Nat.mul_le_mul hq hq) hq
    change 3072 ≤ q^3
    linarith only [h]
  | succ s ih =>
    rw [order_step37 (s+1),show s+1+3=s+3+1 by omega,pow_succ]
    have h₁ := Nat.mul_le_mul ih hq
    have h₂ : 6≤order37 (s+1) := by unfold order37;omega
    linarith only [h₁,h₂]

theorem order_axis37 (hq : 16≤q) (ha : 2304≤a) :
    384*degree37 q a ≤ a := by
  let s := index37 q a
  change 384*order37 s ≤ a
  have hmin : ∀ k<s, q^(k+3)<a := by
    intro k hk
    unfold s index37 at hk
    rw [dif_pos hq] at hk
    exact Nat.lt_of_not_ge (Nat.find_min (degree_exists37 hq a) hk)
  cases hx : s with
  | zero => exact ha
  | succ k => exact (order_own37 hq k).trans (hmin k (by omega)).le

theorem not_tiny37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (ha : 2304≤a) (he : 16*L a b ≤ deficit a b c)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    2*(deficit a b c / L a b) < H ∧ 2 ≤ M := by
  let q := deficit a b c / L a b
  have ht : 0<L a b := by unfold L;omega
  have hq : 16≤q := (Nat.le_div_iff_mul_le ht).mpr he
  have h₀ := order_axis37 hq ha
  obtain ⟨h₁,h₂⟩ := arbitrary_floor37 hs hc he hv h
  change a*q < 192*degree37 q a*H at h₁
  change a < 384*degree37 q a*M at h₂
  constructor
  · change 2*q < H
    suffices hh : (192*degree37 q a)*(2*q)<(192*degree37 q a)*H from
      Nat.lt_of_mul_lt_mul_left hh
    linarith only [h₁,Nat.mul_le_mul_right q h₀]
  · by_contra! hn
    have h₃ := Nat.mul_le_mul_left (384*degree37 q a) (show M ≤ 1 by omega)
    omega

theorem not_tiny_width37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (hq : 16≤q) (hlo : q*L a b ≤ deficit a b c)
    (he : deficit a b c ≤ (q+1)*L a b)
    (hb : 2304≤b) (hw : 32256≤a*q)
    (hv : GenuineMax33 a b c H M) (h : WordWindow31 a b c H M) :
    2*q < H ∧ 2 ≤ M := by
  let v := freeWidth37 a b q
  have h₀ := order_axis37 hq (show 2304 ≤ v by unfold v freeWidth37;omega)
  obtain ⟨h₁,h₂⟩ := full_width_floor37 hs hc hq hlo he hv h
  change v*q < 192*degree37 q v*H at h₁
  change v < 384*degree37 q v*M at h₂
  constructor
  · suffices hh : (192*degree37 q v)*(2*q)<(192*degree37 q v)*H from
      Nat.lt_of_mul_lt_mul_left hh
    linarith only [h₁,Nat.mul_le_mul_right q h₀]
  · by_contra! hn
    have h₃ := Nat.mul_le_mul_left (384*degree37 q v) (show M ≤ 1 by omega)
    omega

theorem thick_residual37 (hs : Strict a b c) (hc : 3*L a b ≤ c)
    (ha : 2304≤a) (he : 16*L a b ≤ deficit a b c)
    (hf : ¬ SpanAt a b c) :
    ∃ H M, GenuineMax33 a b c H M ∧ SharpWindow33 a b c H M ∧
      2*(deficit a b c / L a b) < H ∧ 2≤M := by
  obtain ⟨H,M,hv,h,_⟩ := all_depths33 hs (by omega) hf
  exact ⟨H,M,hv,h,not_tiny37 hs hc ha he hv h.1⟩

#print axioms contact_scale37
#print axioms full_width_floor37
#print axioms not_tiny_width37
#print axioms all_scale_floor37
#print axioms arbitrary_floor37
#print axioms order_axis37
#print axioms not_tiny37
#print axioms thick_residual37
end
end RectangularH3.FortyEight
