import CoreFanVertexReceipt249

/-! Keep proof elaboration abstract rather than unfolding large concrete
integer payloads to infer equalities between the several matrix charts. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open RectangularH3.SmallWide.RepChart153
variable {p k n H m G : ℕ}

theorem fan_cross_integral254
    (x : Fin (p*n-H) → Fin p → ℤ) (y : Fin (p*n-H) → Fin n → ℤ)
    (xt : Fin (p*m-G) → Fin p → ℤ) (yt : Fin (p*m-G) → Fin m → ℤ)
    (F : Matrix (Fin p × Fin m) (Fin G) ℤ) (cols : Fin m → Fin n)
    (hG : G ≤ p*m)
    (hp : (pivotLeft ((fanIntProducts249 xt yt).map (Int.castRingHom ℂ))
         (fanCanonicalPivot234 p m G hG)).det ≠ 0)
    (hK : (F.map (Int.castRingHom ℂ)).mulVecLin.range =
      ((fanIntProducts249 xt yt).map (Int.castRingHom ℂ)).mulVecLin.ker)
    (hI : Function.Injective ((coreOrderedMatrix151 (k:=k) x y (fun i j d => F (i,j) d)
      (orderedExtra157 false cols y F)).map (Int.castRingHom ℂ)).mulVec) :
    fanCrossGate234 p k n H m G := by
  let f := Int.castRingHom ℂ
  have hD : (fanIntProducts249 xt yt).map f =
      Matrix.of (fun l (ij : Fin p × Fin m) => f (xt l ij.1) * f (yt l ij.2)) := by
    apply Matrix.ext
    intro l ij
    exact map_mul f _ _
  rw [hD] at hp hK
  rw [coreOrderedMatrix_map151] at hI
  refine fan_cross_seed_open241 (fun l i => f (x l i)) (fun l j => f (y l j))
    (fun l i => f (xt l i)) (fun l j => f (yt l j)) (F.map f) (fun _ => hp) hK ?_
  simpa [orderedExtra157,Pi.zero_def,f] using hI

theorem fan_diag_integral254
    (x : Fin (p*n-H) → Fin p → ℤ) (y : Fin (p*n-H) → Fin n → ℤ)
    (F : Matrix (Fin p × Fin n) (Fin H) ℤ) (cols : Fin n → Fin n) (hc : cols = id)
    (hH : H ≤ p*n)
    (hp : (pivotLeft ((fanIntProducts249 x y).map (Int.castRingHom ℂ))
         (fanCanonicalPivot234 p n H hH)).det ≠ 0)
    (hK : (F.map (Int.castRingHom ℂ)).mulVecLin.range =
      ((fanIntProducts249 x y).map (Int.castRingHom ℂ)).mulVecLin.ker)
    (hI : Function.Injective ((coreOrderedMatrix151 (k:=k) x y (fun i j d => F (i,j) d)
      (orderedExtra157 true cols y F)).map (Int.castRingHom ℂ)).mulVec) :
    fanDiagGate234 p k n H := by
  let f := Int.castRingHom ℂ
  have hD : (fanIntProducts249 x y).map f =
      Matrix.of (fun l (ij : Fin p × Fin n) => f (x l ij.1)*f (y l ij.2)) := by
    apply Matrix.ext
    intro l ij
    exact map_mul f _ _
  rw [hD] at hp hK
  rw [coreOrderedMatrix_map151,hc] at hI
  have hExtra : (fun l i d => f (orderedExtra157 true id y F l i d)) =
      orderedExtra157 true id (fun l j => f (y l j)) (F.map f) := by
    funext l i d
    simp [f,orderedExtra157,Matrix.map_apply]
  change Function.Injective
    (coreOrderedMatrix151 (k:=k) (fun l i => f (x l i)) (fun l j => f (y l j))
      (fun i j d => f (F (i,j) d)) _).mulVec at hI
  rw [hExtra] at hI
  exact fan_diag_seed_open241 (fun l i => f (x l i)) (fun l j => f (y l j))
    (F.map f) (fun _ => hp) hK hI

#print axioms fan_cross_integral254
#print axioms fan_diag_integral254
end RectangularH3.FortyEight.SmallWide
