import ElevenIntegerRadial

namespace RectangularH3.ElevenCore

/-- The actual complex radial matrix is the integer product matrix
under the characteristic-zero embedding. -/
def augmentedRadialComplex (n h seed : ℕ) (i : Fin 8) :
    Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) ℂ :=
  (augmentedRadialInt n h seed i).map (Int.castRingHom ℂ)

theorem complex_augmented_kernel_zero
    (n h seed : ℕ) (i : Fin 8)
    (C : Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) F)
    (hc : C * (augmentedRadial n h seed i).transpose = 1)
    (z : (Fin (8*n-h) ⊕ Fin n) → ℂ)
    (hz : (augmentedRadialComplex n h seed i).transpose.mulVec z = 0) :
    z = 0 := by
  let A := (augmentedRadialComplex n h seed i).transpose
  let D := (integralRepresentative C).map (Int.castRingHom ℂ)
  have hd : (D * A).det ≠ 0 := by
    have hh := complex_augmented_composite_det n h seed i C hc
    simpa [D, A, augmentedRadialComplex, Matrix.map_mul, Matrix.transpose_map] using hh
  haveI : Invertible (D * A).det := invertibleOfNonzero hd
  have hleft : (D * A)⁻¹ * (D * A) = 1 :=
    Matrix.nonsing_inv_mul _ 
  apply kernel_zero_of_left_inverse (D * A) (D * A)⁻¹ hleft z
  rw [Matrix.mulVec_mulVec]
  change D.mulVec (A.mulVec z) = 0
  rw [show A.mulVec z = 0 from hz]
  simp

theorem complexRadial0_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 1 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert0 radialCert0_check z hz

theorem complexRadial1_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 1 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert1 radialCert1_check z hz

theorem complexRadial2_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 1 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert2 radialCert2_check z hz

theorem complexRadial3_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 1 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert3 radialCert3_check z hz

theorem complexRadial4_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 1 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert4 radialCert4_check z hz

theorem complexRadial5_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 1 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert5 radialCert5_check z hz

theorem complexRadial6_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 2001 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert6 radialCert6_check z hz

theorem complexRadial7_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 2001 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert7 radialCert7_check z hz

theorem complexRadial8_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 2001 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert8 radialCert8_check z hz

theorem complexRadial9_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 2001 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert9 radialCert9_check z hz

theorem complexRadial10_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 2001 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert10 radialCert10_check z hz

theorem complexRadial11_kernel
    (z : (Fin 5 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 3 2001 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert11 radialCert11_check z hz

theorem complexRadial12_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 1 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert12 radialCert12_check z hz

theorem complexRadial13_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 1 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert13 radialCert13_check z hz

theorem complexRadial14_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 1 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert14 radialCert14_check z hz

theorem complexRadial15_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 1 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert15 radialCert15_check z hz

theorem complexRadial16_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 1 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert16 radialCert16_check z hz

theorem complexRadial17_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 1 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert17 radialCert17_check z hz

theorem complexRadial18_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 2001 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert18 radialCert18_check z hz

theorem complexRadial19_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 2001 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert19 radialCert19_check z hz

theorem complexRadial20_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 2001 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert20 radialCert20_check z hz

theorem complexRadial21_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 2001 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert21 radialCert21_check z hz

theorem complexRadial22_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 2001 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert22 radialCert22_check z hz

theorem complexRadial23_kernel
    (z : (Fin 14 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 10 2001 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert23 radialCert23_check z hz

theorem complexRadial24_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 1 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert24 radialCert24_check z hz

theorem complexRadial25_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 1 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert25 radialCert25_check z hz

theorem complexRadial26_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 1 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert26 radialCert26_check z hz

theorem complexRadial27_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 1 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert27 radialCert27_check z hz

theorem complexRadial28_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 1 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert28 radialCert28_check z hz

theorem complexRadial29_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 1 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert29 radialCert29_check z hz

theorem complexRadial30_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 2001 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert30 radialCert30_check z hz

theorem complexRadial31_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 2001 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert31 radialCert31_check z hz

theorem complexRadial32_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 2001 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert32 radialCert32_check z hz

theorem complexRadial33_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 2001 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert33 radialCert33_check z hz

theorem complexRadial34_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 2001 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert34 radialCert34_check z hz

theorem complexRadial35_kernel
    (z : (Fin 9 ⊕ Fin 2) → ℂ)
    (hz : (augmentedRadialComplex 2 7 2001 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert35 radialCert35_check z hz

theorem complexRadial36_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 1 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert36 radialCert36_check z hz

theorem complexRadial37_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 1 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert37 radialCert37_check z hz

theorem complexRadial38_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 1 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert38 radialCert38_check z hz

theorem complexRadial39_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 1 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert39 radialCert39_check z hz

theorem complexRadial40_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 1 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert40 radialCert40_check z hz

theorem complexRadial41_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 1 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert41 radialCert41_check z hz

theorem complexRadial42_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 2001 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert42 radialCert42_check z hz

theorem complexRadial43_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 2001 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert43 radialCert43_check z hz

theorem complexRadial44_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 2001 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert44 radialCert44_check z hz

theorem complexRadial45_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 2001 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert45 radialCert45_check z hz

theorem complexRadial46_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 2001 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert46 radialCert46_check z hz

theorem complexRadial47_kernel
    (z : (Fin 13 ⊕ Fin 3) → ℂ)
    (hz : (augmentedRadialComplex 3 11 2001 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert47 radialCert47_check z hz

theorem complexRadial48_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 1 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert48 radialCert48_check z hz

theorem complexRadial49_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 1 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert49 radialCert49_check z hz

theorem complexRadial50_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 1 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert50 radialCert50_check z hz

theorem complexRadial51_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 1 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert51 radialCert51_check z hz

theorem complexRadial52_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 1 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert52 radialCert52_check z hz

theorem complexRadial53_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 1 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert53 radialCert53_check z hz

theorem complexRadial54_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 2001 (0 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert54 radialCert54_check z hz

theorem complexRadial55_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 2001 (1 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert55 radialCert55_check z hz

theorem complexRadial56_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 2001 (2 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert56 radialCert56_check z hz

theorem complexRadial57_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 2001 (3 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert57 radialCert57_check z hz

theorem complexRadial58_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 2001 (4 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert58 radialCert58_check z hz

theorem complexRadial59_kernel
    (z : (Fin 4 ⊕ Fin 1) → ℂ)
    (hz : (augmentedRadialComplex 1 4 2001 (5 : Fin 8)).transpose.mulVec z = 0) :
    z = 0 :=
  complex_augmented_kernel_zero _ _ _ _ radialCert59 radialCert59_check z hz

#print axioms complex_augmented_kernel_zero

end RectangularH3.ElevenCore
