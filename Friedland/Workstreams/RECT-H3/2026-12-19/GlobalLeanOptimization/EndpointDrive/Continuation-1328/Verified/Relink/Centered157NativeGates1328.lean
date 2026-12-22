import PencilOddGate2320
import PencilMatchingGate2342

namespace RectangularH3.Backwards107
open ShortPencil.Wide

theorem centered_157_absolute_data1328 :
    Strict 25 76 157 ∧ Piece 25 76 157 (deficit 25 76 157) ∧
    expected 25 76 157 = 1166 ∧ expected 25 76 158 = 1169 ∧
    deficit 25 76 157 = 734 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  exact .centered (by decide) (by decide) (by decide) (by decide) (by decide)

theorem centered_157_not_pencil_or_matching1328 :
    ¬ ShortPencil.Wide.Certified 25 76 157 ∧
    ¬ Boundary.Matching.Covers 25 76 157 := by
  constructor
  · decide +kernel
  · unfold Boundary.Matching.Covers Boundary.Matching.Gate Boundary.Matching.maxOwners
    decide +kernel

theorem centered_157_not_odd_pencil1328 :
    ¬ (OddGate2320 25 76 157 1166 ∨ OddGate2320 25 157 76 1166 ∨
      OddGate2320 76 157 25 1166) := by
  rintro (⟨_,hpar,t,u,ht,ho,ha,hm,hb,huA,hh⟩ | ⟨_,hpar,t,u,ht,ho,ha,hm,hb,huA,hh⟩ |
    ⟨_,hpar,t,u,ht,ho,ha,hm,hb,huA,hh⟩)
  · norm_num [L] at hm hb
    omega
  · exact (by decide : ¬(76%2=1)) hpar
  · norm_num [L] at hb
    omega

theorem centered_157_not_mixed_pencil1328 :
    ¬ (MixedThreeGate2342 25 76 157 1166 ∨ MixedThreeGate2342 25 157 76 1166 ∨
      MixedThreeGate2342 76 157 25 1166) := by
  rintro (⟨_,_,hpar,t,u,ht,ho,ha,hm,hb,huA,hh⟩ | ⟨_,_,hpar,t,u,ht,ho,ha,hm,hb,huA,hh⟩ |
    ⟨_,_,hpar,t,u,ht,ho,ha,hm,hb,huA,hh⟩)
  · norm_num [L] at hm hb hh
    omega
  · exact (by decide : ¬(76%2=1)) hpar
  · norm_num [L] at hb
    omega

theorem centered_157_not_spare_integer1328 :
    ¬ (76*157 ≤ 1166+(1166/25)*L 76 157) ∧
    ¬ (25*157 ≤ 1166+(1166/76)*L 25 157) := by
  decide +kernel

end RectangularH3.Backwards107
