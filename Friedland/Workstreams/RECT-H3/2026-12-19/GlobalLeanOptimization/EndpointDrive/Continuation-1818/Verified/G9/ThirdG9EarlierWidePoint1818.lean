import ThirdG9EvenWideValidP371300
import ThirdG9OddWideValid1444
import ThirdG9MixedHitExample1741

namespace RectangularH3.Backwards107
open scoped Nat

/-- The already accepted mixed hit example belongs to neither of the
earlier two G9 hits. This module imports no native Scope object. -/
theorem mixed_g9_point_distinct_hits1818 :
    ¬thirdG9EvenWideHitP371300 14 117 155 ∧
    ¬thirdG9OddWideHit1444 14 117 155 ∧ thirdG9MixedHit1702 14 117 155 := by
  have hr : expected 14 117 155=894 := by decide +kernel
  have he : ¬thirdG9EvenWideHitP371300 14 117 155 := by
    rintro ⟨u,q,v,t,_,_,ht,_,_,_,ha,_,_,_,_,_,_,hParity⟩
    have ht' : t=6 := by omega
    subst t
    norm_num [L] at hParity
  have ho : ¬thirdG9OddWideHit1444 14 117 155 := by
    rintro ⟨u,q,v,t,hR,hc,ht,hq,hqt,_,ha,_,_,_,_,_,_,_,hu,_⟩
    have ht' : t=6 := by omega
    subst t
    rw [hr] at hR
    omega
  exact ⟨he,ho,third_g9_mixed_hit_14_117_155_1741⟩

end RectangularH3.Backwards107
