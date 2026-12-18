import ElevenConcreteMinors
import ElevenInverseChecks
import ElevenCharacteristicZero

namespace RectangularH3.ElevenCore

/-- Canonical integer representatives of the literal coefficient matrix.
All coefficients of the original equations reduce to these representatives. -/
def integralRepresentative {ι κ : Type*}
    (A : Matrix ι κ F) : Matrix ι κ ℤ :=
  fun i j => (A i j).val

theorem integralRepresentative_mod {ι κ : Type*} (A : Matrix ι κ F) :
    (integralRepresentative A).map (Int.castRingHom F) = A := by
  ext i j
  simp [integralRepresentative, Matrix.map_apply]

theorem representative_complex_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι F) (h : C * A = 1) :
    ((integralRepresentative A).map (Int.castRingHom ℂ)).det ≠ 0 := by
  apply complex_det_ne_zero_of_mod
  rw [integralRepresentative_mod]
  exact det_ne_zero_of_left_inverse A C h

/-- Any actual integer lift with the same reduction has nonzero complex
determinant, not merely the canonical representative. -/
theorem actual_lift_complex_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A C : Matrix ι ι F) (M : Matrix ι ι ℤ)
    (h : C * A = 1) (hm : M.map (Int.castRingHom F) = A) :
    (M.map (Int.castRingHom ℂ)).det ≠ 0 := by
  apply complex_det_ne_zero_of_mod
  rw [hm]
  exact det_ne_zero_of_left_inverse A C h

theorem complexMinor0_nonzero :
    ((integralRepresentative actualMinor0).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse0

theorem complexMinor1_nonzero :
    ((integralRepresentative actualMinor1).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse1

theorem complexMinor2_nonzero :
    ((integralRepresentative actualMinor2).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse2

theorem complexMinor3_nonzero :
    ((integralRepresentative actualMinor3).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse3

theorem complexMinor4_nonzero :
    ((integralRepresentative actualMinor4).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse4

theorem complexMinor5_nonzero :
    ((integralRepresentative actualMinor5).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse5

theorem complexMinor6_nonzero :
    ((integralRepresentative actualMinor6).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse6

theorem complexMinor7_nonzero :
    ((integralRepresentative actualMinor7).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse7

theorem complexMinor8_nonzero :
    ((integralRepresentative actualMinor8).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse8

theorem complexMinor9_nonzero :
    ((integralRepresentative actualMinor9).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse9

theorem complexMinor10_nonzero :
    ((integralRepresentative actualMinor10).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse10

theorem complexMinor11_nonzero :
    ((integralRepresentative actualMinor11).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse11

theorem complexMinor12_nonzero :
    ((integralRepresentative actualMinor12).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse12

theorem complexMinor13_nonzero :
    ((integralRepresentative actualMinor13).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse13

theorem complexMinor14_nonzero :
    ((integralRepresentative actualMinor14).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse14

theorem complexMinor15_nonzero :
    ((integralRepresentative actualMinor15).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse15

theorem complexMinor16_nonzero :
    ((integralRepresentative actualMinor16).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse16

theorem complexMinor17_nonzero :
    ((integralRepresentative actualMinor17).map (Int.castRingHom ℂ)).det ≠ 0 :=
  representative_complex_det _ _ actual_inverse17

#print axioms actual_lift_complex_det
end RectangularH3.ElevenCore
