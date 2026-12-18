import ElevenIntegerMatrix
import ElevenRankCertificate

namespace RectangularH3.ElevenCore

theorem complex_actual_minor_kernel
    (n h m k N : ℕ) (diag : Bool) (selected : List ℕ)
    (C : Matrix (Fin N) (Fin N) F)
    (hc : C * concreteMinor n h m k N diag selected = 1)
    (z : Fin N → ℂ)
    (hz : ((concreteMinorInt n h m k N diag selected).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 := by
  let A := (concreteMinorInt n h m k N diag selected).map (Int.castRingHom ℂ)
  have hd : A.det ≠ 0 :=
    actual_lift_complex_det _ C _ hc (concreteMinorInt_mod n h m k N diag selected)
  letI : Invertible A.det := invertibleOfNonzero hd
  exact kernel_zero_of_left_inverse A A⁻¹ (Matrix.nonsing_inv_mul A) z hz

theorem actualComplexMinor0_det :
    ((concreteMinorInt 1 3 1 3 40 false selectedRows0).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse0 _ actual_inverse0
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor0_kernel (z : Fin 40 → ℂ)
    (hz : ((concreteMinorInt 1 3 1 3 40 false selectedRows0).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse0 actual_inverse0 z hz

theorem actualComplexMinor1_det :
    ((concreteMinorInt 1 3 1 3 40 true selectedRows1).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse1 _ actual_inverse1
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor1_kernel (z : Fin 40 → ℂ)
    (hz : ((concreteMinorInt 1 3 1 3 40 true selectedRows1).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse1 actual_inverse1 z hz

theorem actualComplexMinor2_det :
    ((concreteMinorInt 1 3 3 10 120 false selectedRows2).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse2 _ actual_inverse2
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor2_kernel (z : Fin 120 → ℂ)
    (hz : ((concreteMinorInt 1 3 3 10 120 false selectedRows2).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse2 actual_inverse2 z hz

theorem actualComplexMinor3_det :
    ((concreteMinorInt 3 10 1 3 112 false selectedRows3).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse3 _ actual_inverse3
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor3_kernel (z : Fin 112 → ℂ)
    (hz : ((concreteMinorInt 3 10 1 3 112 false selectedRows3).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse3 actual_inverse3 z hz

theorem actualComplexMinor4_det :
    ((concreteMinorInt 3 10 3 10 336 false selectedRows4).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse4 _ actual_inverse4
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor4_kernel (z : Fin 336 → ℂ)
    (hz : ((concreteMinorInt 3 10 3 10 336 false selectedRows4).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse4 actual_inverse4 z hz

theorem actualComplexMinor5_det :
    ((concreteMinorInt 3 10 3 10 336 true selectedRows5).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse5 _ actual_inverse5
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor5_kernel (z : Fin 336 → ℂ)
    (hz : ((concreteMinorInt 3 10 3 10 336 true selectedRows5).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse5 actual_inverse5 z hz

theorem actualComplexMinor6_det :
    ((concreteMinorInt 3 10 2 7 224 false selectedRows6).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse6 _ actual_inverse6
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor6_kernel (z : Fin 224 → ℂ)
    (hz : ((concreteMinorInt 3 10 2 7 224 false selectedRows6).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse6 actual_inverse6 z hz

theorem actualComplexMinor7_det :
    ((concreteMinorInt 2 7 3 10 216 false selectedRows7).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse7 _ actual_inverse7
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor7_kernel (z : Fin 216 → ℂ)
    (hz : ((concreteMinorInt 2 7 3 10 216 false selectedRows7).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse7 actual_inverse7 z hz

theorem actualComplexMinor8_det :
    ((concreteMinorInt 2 7 2 7 144 false selectedRows8).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse8 _ actual_inverse8
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor8_kernel (z : Fin 144 → ℂ)
    (hz : ((concreteMinorInt 2 7 2 7 144 false selectedRows8).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse8 actual_inverse8 z hz

theorem actualComplexMinor9_det :
    ((concreteMinorInt 2 7 2 7 144 true selectedRows9).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse9 _ actual_inverse9
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor9_kernel (z : Fin 144 → ℂ)
    (hz : ((concreteMinorInt 2 7 2 7 144 true selectedRows9).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse9 actual_inverse9 z hz

theorem actualComplexMinor10_det :
    ((concreteMinorInt 2 7 3 11 216 false selectedRows10).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse10 _ actual_inverse10
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor10_kernel (z : Fin 216 → ℂ)
    (hz : ((concreteMinorInt 2 7 3 11 216 false selectedRows10).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse10 actual_inverse10 z hz

theorem actualComplexMinor11_det :
    ((concreteMinorInt 3 11 2 7 208 false selectedRows11).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse11 _ actual_inverse11
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor11_kernel (z : Fin 208 → ℂ)
    (hz : ((concreteMinorInt 3 11 2 7 208 false selectedRows11).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse11 actual_inverse11 z hz

theorem actualComplexMinor12_det :
    ((concreteMinorInt 3 11 3 11 312 false selectedRows12).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse12 _ actual_inverse12
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor12_kernel (z : Fin 312 → ℂ)
    (hz : ((concreteMinorInt 3 11 3 11 312 false selectedRows12).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse12 actual_inverse12 z hz

theorem actualComplexMinor13_det :
    ((concreteMinorInt 3 11 3 11 312 true selectedRows13).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse13 _ actual_inverse13
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor13_kernel (z : Fin 312 → ℂ)
    (hz : ((concreteMinorInt 3 11 3 11 312 true selectedRows13).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse13 actual_inverse13 z hz

theorem actualComplexMinor14_det :
    ((concreteMinorInt 3 11 1 4 104 false selectedRows14).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse14 _ actual_inverse14
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor14_kernel (z : Fin 104 → ℂ)
    (hz : ((concreteMinorInt 3 11 1 4 104 false selectedRows14).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse14 actual_inverse14 z hz

theorem actualComplexMinor15_det :
    ((concreteMinorInt 1 4 3 11 96 false selectedRows15).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse15 _ actual_inverse15
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor15_kernel (z : Fin 96 → ℂ)
    (hz : ((concreteMinorInt 1 4 3 11 96 false selectedRows15).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse15 actual_inverse15 z hz

theorem actualComplexMinor16_det :
    ((concreteMinorInt 1 4 1 4 32 false selectedRows16).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse16 _ actual_inverse16
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor16_kernel (z : Fin 32 → ℂ)
    (hz : ((concreteMinorInt 1 4 1 4 32 false selectedRows16).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse16 actual_inverse16 z hz

theorem actualComplexMinor17_det :
    ((concreteMinorInt 1 4 1 4 32 true selectedRows17).map
      (Int.castRingHom ℂ)).det ≠ 0 :=
  actual_lift_complex_det _ inverse17 _ actual_inverse17
    (concreteMinorInt_mod _ _ _ _ _ _ _)

theorem actualComplexMinor17_kernel (z : Fin 32 → ℂ)
    (hz : ((concreteMinorInt 1 4 1 4 32 true selectedRows17).map
      (Int.castRingHom ℂ)).mulVec z = 0) : z = 0 :=
  complex_actual_minor_kernel _ _ _ _ _ _ _ inverse17 actual_inverse17 z hz

#print axioms complex_actual_minor_kernel
end RectangularH3.ElevenCore
