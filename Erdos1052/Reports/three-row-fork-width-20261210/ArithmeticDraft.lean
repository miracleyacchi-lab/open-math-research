import Mathlib

/-! Report-only arithmetic candidates; not compiled or imported. -/
namespace ThreeRowForkWidthDraft

theorem fork_second_defect_identity (H J B d t : ℤ) :
    J*(H*d-(t+d))-B*(H-1)+(J*d-B) =
      H*(J*d-B)-J*t := by ring

theorem split_expansion (H J L b c Q t d : ℤ) (hQ : Q = t+d) :
    Q*((L*c*(H-1)-1)*(J*b-1))-L*H*J*b*c*t =
      L*H*J*b*c*d-Q*(L*c*H+(L*c+1)*J*b-(L*c+1)) := by
  rw [hQ]
  ring

theorem fork_margin :
    (82001 : ℚ)/1000000 + 2*(165/1000) + 274/1000 <
      1 - 82001/1000000 - 165/1000 := by norm_num

theorem split_margin :
    (19 : ℚ)/100 - 1/100 - 2*(25001/1000000) > 129/1000 := by
  norm_num

theorem width_cost (u v q r : ℕ) (h1 : 1 ≤ u+q) (h2 : 1 ≤ v+r) :
    2 ≤ u+v+q+r := by omega

end ThreeRowForkWidthDraft
