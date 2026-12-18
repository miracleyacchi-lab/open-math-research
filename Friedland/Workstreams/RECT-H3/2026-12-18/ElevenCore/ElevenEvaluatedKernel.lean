import ElevenTypeDispatch

namespace RectangularH3.ElevenCore

theorem evaluated_ordered_kernel_zero {I : Type*} [DecidableEq I]
    (s t : I) (n h m k N : ℕ)
    (pick : Fin N → Row n h m k) (e : Fin N ≃ Unknown n h m)
    (x : ProductVariable I → ℂ)
    (hd : MvPolynomial.eval x
      (orderedPolynomialMinor s t n h m k N pick e).det ≠ 0)
    (z : Unknown n h m → ℂ)
    (hz : ((parametricRows s t n h m k).map
      (MvPolynomial.eval x)).mulVec z = 0) : z = 0 := by
  let A := (parametricRows s t n h m k).map (MvPolynomial.eval x)
  let B : Matrix (Fin N) (Fin N) ℂ := fun i j => A (pick i) (e j)
  have hb : B.det ≠ 0 := by
    rw [RingHom.map_det] at hd
    exact hd
  letI : Invertible B.det := invertibleOfNonzero hb
  have hB : B.mulVec (fun j => z (e j)) = 0 :=
    selected_reindexed_zero A e pick z hz
  have hzero := kernel_zero_of_left_inverse B B⁻¹
    (Matrix.nonsing_inv_mul B) _ hB
  funext p
  obtain ⟨j,hj⟩ := e.surjective p
  have hh := congrFun hzero j
  change z (e j) = 0 at hh
  simpa [hj] using hh

theorem evaluated_radial_kernel_zero {I : Type*}
    (s : I) (n h : ℕ) (i : Fin 8)
    (C : Matrix (Fin (8*n-h) ⊕ Fin n) (Fin 8 × Fin n) F)
    (x : ProductVariable I → ℂ)
    (hd : MvPolynomial.eval x (radialPolynomialMinor s n h i C).det ≠ 0)
    (z : (Fin (8*n-h) ⊕ Fin n) → ℂ)
    (hz : ((parametricRadial s n h i).map
      (MvPolynomial.eval x)).transpose.mulVec z = 0) : z = 0 := by
  let A := ((parametricRadial s n h i).map (MvPolynomial.eval x)).transpose
  let D := (integralRepresentative C).map (Int.castRingHom ℂ)
  have hb : (D*A).det ≠ 0 := by
    rw [RingHom.map_det] at hd
    simpa [radialPolynomialMinor, D, A, Matrix.map_mul,
      Matrix.transpose_map, Matrix.map_map, RingHom.comp_apply] using hd
  letI : Invertible (D*A).det := invertibleOfNonzero hb
  apply kernel_zero_of_left_inverse (D*A) (D*A)⁻¹
    (Matrix.nonsing_inv_mul _) z
  rw [Matrix.mulVec_mulVec]
  change D.mulVec (A.mulVec z) = 0
  rw [show A.mulVec z = 0 from hz]
  simp

#print axioms evaluated_ordered_kernel_zero
#print axioms evaluated_radial_kernel_zero

end RectangularH3.ElevenCore
