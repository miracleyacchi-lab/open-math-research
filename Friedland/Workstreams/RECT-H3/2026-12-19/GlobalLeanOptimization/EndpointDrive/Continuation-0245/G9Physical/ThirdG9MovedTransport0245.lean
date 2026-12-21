import ThirdG9MovedMatrix0245

namespace RectangularH3.ThirdG9
noncomputable section
open Matrix MvPolynomial
open scoped BigOperators

theorem g9_moved_physical_hzero0245 {a b c r : ℕ} {S B : Type*} [Fintype S] [Fintype B]
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (group : Fin r → Fin c)
    (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (moves : B → G9MovedBridge0245 a b r) (δ : ℂ) (hδ : δ ≠ 0)
    (hx : ∀ s, x (moves s).label = x (moves s).leftOwner + δ•(moves s).dx)
    (hy : ∀ s, y (moves s).label = y (moves s).rightOwner + δ•(moves s).dy)
    (h : Function.Surjective (g9MovedZero0245 x y group extra order picks moves).mulVec) :
    Function.Surjective (g9PhysicalZeroMatrix2342 x y _ extra order picks).mulVec := by
  classical
  apply (g9_weighted_dual_hzero2342 x y (g9AxisBase0245 group) extra order picks).mpr
  intro w hOrd hCross
  let A := g9MovedZero0245 x y group extra order picks moves
  have hw : Aᵀ.mulVec w = 0 := by
    funext q
    rcases q with (q|q)|⟨t,e⟩
    · exact congrFun hOrd q
    · exact hCross q
    · have hl := g9_actual_moved_radials0245 x y group (moves t) δ hδ (hx t) (hy t) w hOrd
      cases e
      · change (∑ u : TensorIndex a b c,
            (moves t).dx u.1 * y (moves t).label u.2.1 *
              (Pi.single (group (moves t).leftOwner) 1 : Fin c → ℂ) u.2.2 * w u) = 0
        rw [g9_axis_product_dual0245]
        exact hl.1
      · change (∑ u : TensorIndex a b c,
            x (moves t).label u.1 * (moves t).dy u.2.1 *
              (Pi.single (group (moves t).rightOwner) 1 : Fin c → ℂ) u.2.2 * w u) = 0
        rw [g9_axis_product_dual0245]
        exact hl.2
  funext i
  obtain ⟨v,hv⟩ := h (Pi.single i 1)
  have hv' : A.mulVec v = Pi.single i 1 := hv
  have hh := Matrix.dotProduct_transpose_mulVec A v w
  rw [hw,hv',dotProduct_zero,dotProduct_single_one] at hh
  exact hh.symm

/-- Use one common δ on the literal raw polynomial ring. Only the
adjoined divided radial columns are special-fibre data; at a common
nonzero δ they impose no new condition on the true physical matrix. -/
theorem g9_actual_hzero_of_moved_fibre0245 {a b c r : ℕ} {S B : Type*} [Fintype S] [Fintype B]
    (X : Fin r → Fin a → MvPolynomial Unit ℂ)
    (Y : Fin r → Fin b → MvPolynomial Unit ℂ) (group : Fin r → Fin c)
    (extra : Fin r → Fin c → ℂ) (order : Fin r → ℕ)
    (picks : S → G9WeightedPick2342 (g9AxisBase0245 group) order)
    (moves : B → G9MovedBridge0245 a b r)
    (hx : ∀ (z : Unit → ℂ) s,
      (fun i => eval z (X (moves s).label i)) =
        (fun i => eval z (X (moves s).leftOwner i)) + z ()•(moves s).dx)
    (hy : ∀ (z : Unit → ℂ) s,
      (fun j => eval z (Y (moves s).label j)) =
        (fun j => eval z (Y (moves s).rightOwner j)) + z ()•(moves s).dy)
    (h0 : Function.Surjective ((g9MovedPoly0245 X Y group extra order picks moves).map
      (eval (fun _ => 0))).mulVec) :
    ∃ z : Unit → ℂ, z () ≠ 0 ∧
      Function.Surjective (g9PhysicalZeroMatrix2342 (fun t i => eval z (X t i))
        (fun t j => eval z (Y t j)) _ extra order picks).mulVec := by
  have hne : Contact.Generic (fun q : Unit → ℂ => q () ≠ 0) := by
    refine ⟨MvPolynomial.X (), X_ne_zero _, ?_⟩
    intro q h
    simpa using h
  have hN := Contact.generic_surjective (g9MovedPoly0245 X Y group extra order picks moves)
    ⟨fun _ => 0,h0⟩
  obtain ⟨z,hz,hn⟩ := (hN.and hne).nonempty
  rw [g9_moved_poly_eval0245] at hz
  exact ⟨z,hn,g9_moved_physical_hzero0245 _ _ group extra order picks moves
    (z ()) hn (hx z) (hy z) hz⟩

#print axioms g9_axis_product_dual0245
#print axioms g9_moved_physical_hzero0245
#print axioms g9_actual_hzero_of_moved_fibre0245
end
end RectangularH3.ThirdG9
