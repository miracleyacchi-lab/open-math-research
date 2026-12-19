import CoreFanNativeMarkedShort501
import CoreFanActualMargins198

namespace RectangularH3.FortyEight.SmallWide
open scoped Nat

/-- Numeric guards for the literal selected count, not a second choice of k. -/
theorem coreFan_low_selection_guards508 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (hA : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (hdef : 3*b<deficit a b c)
    (hq : (q:ℤ)=⌈(deficit a b c:ℝ)/L a b +
      max 0 ((L a b:ℝ)/((c:ℝ)-L a b)-1)⌉) :
    let k := q+2
    L a b < c ∧ L a b < deficit a b c ∧
      5≤k ∧ k≤10 ∧ k≤b ∧
      deficit a b c < (k-1)*(b-k) ∧
      deficit a b c ⌈/⌉ (b-1) ≤ k-1 := by
  let l : ℝ := L a b
  let Q : ℝ := (deficit a b c:ℝ)/l
  let U : ℝ := l/((c:ℝ)-l)
  obtain ⟨⟨_,hU⟩,hQ,_,hL⟩ := coreFan_critical_input198 s ha hb hc
  have hl : 0<l := by
    have h : 0<L a b := by unfold L; omega
    dsimp [l]
    exact_mod_cast h
  have hQe : Q*l=(deficit a b c:ℝ) := div_mul_cancel₀ _ hl.ne'
  have hQlo : (3:ℝ)*b<Q*l := by rw [hQe]; exact_mod_cast hdef
  have hs := coreFan_real_selection198 (by exact_mod_cast ha) (by exact_mod_cast hA)
    (by exact_mod_cast hb) hL hQlo hQ hU
  change (q:ℤ)=⌈Q+max 0 (U-1)⌉ at hq
  dsimp only at hs
  rw [← hq] at hs
  have hq3 : 3≤q := by exact_mod_cast hs.1
  have hq8 : q≤8 := by exact_mod_cast hs.2.1
  let k := q+2
  have hkb : k≤b := by dsimp [k]; omega
  have hB : 0<(b:ℝ)-(k:ℝ) := by
    have h : k<b := by dsimp [k]; omega
    exact sub_pos.mpr (by exact_mod_cast h)
  have hy := hs.2.2.2.2
  have hy' : Q*l/((b:ℝ)-(k:ℝ)) < (k:ℝ)-1 := by
    dsimp [k]
    push_cast at hy ⊢
    convert hy using 1; ring
  have h := (div_lt_iff₀ hB).mp hy'
  rw [hQe] at h
  have hk1 : 1≤k := by dsimp [k]; omega
  have hNatC : (deficit a b c:ℝ)<((k-1:ℕ):ℝ)*((b-k:ℕ):ℝ) := by
    simpa only [Nat.cast_sub hk1,Nat.cast_sub hkb,Nat.cast_one] using h
  have hE : deficit a b c < (k-1)*(b-k) := by exact_mod_cast hNatC
  have hLC : L a b < c := by unfold L at hc ⊢; omega
  have hLE : L a b < deficit a b c := by unfold L; omega
  exact ⟨hLC,hLE,by omega,by omega,hkb,hE,
    fan_native_prefix_cap_of_margin501 (by omega) (by omega) hE⟩

#print axioms coreFan_low_selection_guards508
end RectangularH3.FortyEight.SmallWide
