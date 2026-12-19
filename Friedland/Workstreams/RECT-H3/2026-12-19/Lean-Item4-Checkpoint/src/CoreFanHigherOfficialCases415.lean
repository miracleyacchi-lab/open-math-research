import CoreFanHigherDispatch410

namespace RectangularH3.FortyEight.SmallWide

theorem higher_official_cases415 {a b c : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c) :
    ∃ q : ℕ, (q:ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉ ∧
      let B := b-(q+2)
      let h := (deficit a b c+B-1)/B
      h=q ∨ h=q+1 := by
  let t : ℝ := ((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)
  let q := (⌈t⌉ : ℤ).toNat
  have hn : 0≤t := by
    unfold t
    exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_max_left ..)
  have hq : (q:ℤ)=⌈t⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg hn)
  exact ⟨q,hq,fan_actual_height_dispatch410 s ha ha' hb hc he hq⟩

#print axioms higher_official_cases415
end RectangularH3.FortyEight.SmallWide
