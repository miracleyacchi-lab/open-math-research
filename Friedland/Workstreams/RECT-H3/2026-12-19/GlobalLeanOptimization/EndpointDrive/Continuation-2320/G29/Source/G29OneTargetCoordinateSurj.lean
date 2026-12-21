import G29OneTargetCoordinateChart

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

noncomputable def placedProducts {V : Type*} {k : Nat} (U : V → Fin k → Fin k → ℂ) :
    Matrix (Fin k × V) (V × Fin k) ℂ := by
  classical
  exact Matrix.of fun (r,c) (v,j) => if v = c then U v j r else 0

/-- The literal projected products along the assigned standard Z
coordinates give a surjective matrix, not just a dimension count. -/
theorem placed_products_surj {V : Type*} [Fintype V] {k : Nat}
    (U : V → Fin k → Fin k → ℂ)
    (hind : ∀ v, LinearIndependent ℂ (U v)) :
    Function.Surjective (placedProducts U).mulVec := by
  classical
  intro y
  have h (v : V) : ∃ w : Fin k → ℂ,
      (Matrix.of fun r j => U v j r).mulVec w = (fun r => y (r,v)) := by
    apply Matrix.mulVec_surjective_iff_isUnit.mpr
    apply Matrix.mulVec_injective_iff_isUnit.mp
    apply Matrix.mulVec_injective_iff.mpr
    exact hind v
  choose w hw using h
  refine ⟨fun p => w p.1 p.2, ?_⟩
  funext rc
  rcases rc with ⟨r,c⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, placedProducts, Matrix.of_apply]
  rw [Finset.sum_eq_single c]
  · simpa [Matrix.mulVec, dotProduct] using congrFun (hw c) r
  · intro b _ hb
    simp [hb]
  · simp

#print axioms placed_products_surj
end RectangularH3.G29OneTarget
