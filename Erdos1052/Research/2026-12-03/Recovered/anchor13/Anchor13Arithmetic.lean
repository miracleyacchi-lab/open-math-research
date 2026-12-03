import Mathlib

/-! Auxiliary arithmetic only. Not the official H2 proof.
The finite path recurrence, graph normalization and source arguments still require formal integration. -/
namespace Erdos1052Anchor13Arithmetic

def anchorCap : ℚ := 60756590035326253113776605807947978790741609628519782511361650505809920000000000000000000000000000000000000000000 / 30588914494345081975471895538068586863026702397691257669675123015706133721674143117749818775896561319357583880821
def threshold8 : ℚ := 11641532182693481445312500000000 / 5843503458891063928604125976691
def threshold2 : ℚ := 36379788070917129516601562500 / 22737367544323205947875976563

theorem path_step (p q : ℚ) (hp : 1 < p) (hq : 2*p-1 ≤ q) :
    ((p+1)/p) * ((q+1)/(q-1)) ≤ (p+1)/(p-1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hq1 : 0 < q-1 := by linarith
  have h : (q+1)/(q-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ hq1 hp1).2
    nlinarith only [hq]
  calc
    ((p+1)/p) * ((q+1)/(q-1)) ≤ ((p+1)/p) * (p/(p-1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (p+1)/(p-1) := by
      field_simp [ne_of_gt hp0, ne_of_gt hp1] <;> ring

theorem cap_lt_threshold : anchorCap < threshold8 := by
  norm_num [anchorCap, threshold8]

theorem cap_without_three : (3/4 : ℚ) * anchorCap < threshold2 := by
  norm_num [anchorCap, threshold2]

theorem cap_large_parent (p : ℚ) (hp : 665 ≤ p) :
    anchorCap * ((p+1)/(p-1)) < threshold8 := by
  have hpos : 0 < p-1 := by linarith
  have h : (p+1)/(p-1) ≤ (666/664 : ℚ) := by
    apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 664)).2
    linarith
  have hc : 0 ≤ anchorCap := by norm_num [anchorCap]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hc) (by norm_num [anchorCap, threshold8])

theorem cap_large_root (p : ℚ) (hp : 332 ≤ p) :
    anchorCap * ((p+1)/p) < threshold8 := by
  have hpos : 0 < p := by linarith
  have h : (p+1)/p ≤ (333/332 : ℚ) := by
    apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 332)).2
    linarith
  have hc : 0 ≤ anchorCap := by norm_num [anchorCap]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hc) (by norm_num [anchorCap, threshold8])

theorem small_odd_case (a : ℕ) (ha : 6 ≤ a) (hb : a ≤ 7) (hc : a % 2 = 1) : a = 7 := by
  omega

#print axioms path_step
#print axioms cap_lt_threshold
#print axioms cap_without_three
#print axioms cap_large_parent
#print axioms cap_large_root
#print axioms small_odd_case
end Erdos1052Anchor13Arithmetic
