import ThirdG9MixedValid1702

namespace RectangularH3.Backwards107
open scoped Nat

/-- Concrete check of the nonempty mixed hit, not a Scope/Cap claim. -/
theorem third_g9_mixed_hit_14_117_155_1741 :
    thirdG9MixedHit1702 14 117 155 := by
  have hr : expected 14 117 155=894 := by
    change (253890 : ℕ) ⌈/⌉ 284=894
    apply le_antisymm
    · exact (_root_.ceilDiv_le_iff_le_mul (by norm_num : 0<(284:ℕ))).2 (by norm_num)
    · by_contra h
      have h' : (253890 : ℕ) ⌈/⌉ 284≤893 := by omega
      have hbad := (_root_.ceilDiv_le_iff_le_mul (by norm_num : 0<(284:ℕ))).1 h'
      norm_num at hbad
  refine ⟨7,1,146,6,?_⟩
  norm_num [hr,L]

end RectangularH3.Backwards107
