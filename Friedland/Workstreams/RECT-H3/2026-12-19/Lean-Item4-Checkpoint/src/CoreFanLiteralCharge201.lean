import CoreFanNormalizeCharge199

namespace RectangularH3.FortyEight.SmallWide

theorem coreFan_cast_sub_max201 (a b : ℕ) :
    ((a-b : ℕ) : ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h,max_eq_right]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast h)

theorem coreFan_literal_charge201 {l e c r w g fee : ℕ} {f : ℝ}
    (hl : 0<l) (hc : l<c) (hw : 0<w) (_hwL : w≤l) (hE : w+g≤e)
    (hRank : (c:ℝ)*((e:ℝ)/l)≤r)
    (hFee : f*((l:ℝ)-w)*g ≤ fee)
    (hBudget : fee + (1+r*w-c*(w+g)) ≤ (w+g)*(e-(w+g))) :
    higherCharge199 ((e:ℝ)/l-1) ((l:ℝ)/((c:ℝ)-l)) ((w:ℝ)/l) ((g:ℝ)/w)
      f (1/((l:ℝ)*w)) := by
  have hBudget' : (fee:ℝ) + ((1+r*w-c*(w+g) : ℕ):ℝ) ≤
      ((w+g:ℕ):ℝ)*((e-(w+g):ℕ):ℝ) := by exact_mod_cast hBudget
  rw [coreFan_cast_sub_max201, Nat.cast_sub hE] at hBudget'
  push_cast at hBudget'
  have hCharge := (add_le_add_right hFee
    (max 0 ((1:ℝ)+(r:ℝ)*w-c*((w:ℝ)+g)))).trans (by simpa only [add_comm] using hBudget')
  exact higher_normalize_charge199 (by exact_mod_cast hl) (by exact_mod_cast hc)
    (by exact_mod_cast hw) hRank (by simpa only [add_comm] using hCharge)

theorem coreFan_discount_fee201 {b k u : ℝ} (hk : 1≤k) (hb : 0<b-k+1)
    (hu : b-k+1≤u) :
    k*((b-2*k+2)/(b-k+1))*u ≤ k*(u-k+1) := by
  have hk0 : 0≤k := by linarith
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk0
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hb).2
  have hm : 0≤(k-1)*(u-(b-k+1)) :=
    mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hu)
  nlinarith

#print axioms coreFan_literal_charge201
#print axioms coreFan_discount_fee201
end RectangularH3.FortyEight.SmallWide
