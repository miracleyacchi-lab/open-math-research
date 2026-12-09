import Mathlib

/-!
Arithmetic draft for mixed-three-row-harmonic-20261210.
Not compiled in this environment, not an active import and not an official proof.
-/
namespace MixedThreeRowDraft

theorem fork_expansion (H J L b c Q t d : ℤ) (hQ : Q = t + d) :
    Q * (L * c * (H - 1) * (J * b - 1) - 1) - L * H * J * b * c * t =
      L * H * J * b * c * d - Q * (L * c * (H + J * b - 1) + 1) := by
  rw [hQ]
  ring

theorem split_expansion (H J L b c Q t d : ℤ) (hQ : Q = t + d) :
    Q * ((L * c * (H - 1) - 1) * (J * b - 1)) - L * H * J * b * c * t =
      L * H * J * b * c * d -
        Q * (L * c * H + (L * c + 1) * J * b - (L * c + 1)) := by
  rw [hQ]
  ring

theorem split_residual_identity (U J R b r C t : ℤ) (hr : R = b * r) :
    C * ((U - R) * (J * b - 1)) - t * U * J - r * (C * b - t) =
      C * (U * (J * b - 1) - R * J * b) - t * (U * J - r) := by
  rw [hr]
  ring

theorem fork_modulus_margins :
    (447000 : ℚ)/1000000 + 82001/1000000 + 24/100 <
      1 - 82001/1000000 - 12/100 := by
  norm_num

theorem split_modulus_margins :
    (447000 : ℚ)/1000000 + 1/10 < 55/100 ∧
    (55 : ℚ)/100 + 1/10 + 82001/1000000 < 1 - 82001/1000000 - 1/10 ∧
    (75 : ℚ)/100 < 1 - 82001/1000000 - 1/10 := by
  norm_num

end MixedThreeRowDraft
