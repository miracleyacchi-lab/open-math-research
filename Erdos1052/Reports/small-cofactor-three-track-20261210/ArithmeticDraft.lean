import Mathlib

/-!
Report-only arithmetic candidates for the small-cofactor mixed-block proof.
Not compiled here, not an active verification import, not an official proof.
-/
namespace SmallCofactorThreeTrackDraft

/-- Shared by pure two-plus-one and decorated split. -/
theorem affine_cancellation (U J R C q r d t : ℤ)
    (hQ : C*q*r = t+d) :
    (J*d-C*q)*(U*d-R*C*r) =
      C*R*t+d*(U*J*d-C*(U*q+R*J*r-R)) := by
  linear_combination C*R*hQ

theorem high_congruence_identity (U J R C q r d t : ℤ)
    (hQ : C*q*r = t+d) :
    q*(U*J*d-C*(U*q+R*J*r-R))+R*(J*d-C*q) =
      U*q*(J*d-C*q)-R*J*t := by
  linear_combination -R*J*hQ

theorem singleton_cancellation (U J R C q r d t : ℤ)
    (hQ : C*q*r = t+d) :
    (J*r-1)*(U*d-R*C*r) =
      U*t+r*(U*J*d-C*(U*q+R*J*r-R)) := by
  linear_combination U*hQ

theorem quotient_system (H X Y L E M v A t : ℤ)
    (hH : H = X*Y) (hE : E = X*M-v)
    (hA : M+A = Y*E-L*t) :
    H*M-L*t = M+A+Y*v := by
  rw [hH, hA, hE]
  ring

theorem decorated_final_margin :
    (35 : ℚ)/1000+1/1000000 < 44999/1000000 := by
  norm_num

theorem pure_small_root_margin :
    (1 : ℚ)/100 + 13/100+2*(25001/1000000)+3*(1/5) < 1 := by
  norm_num

end SmallCofactorThreeTrackDraft
