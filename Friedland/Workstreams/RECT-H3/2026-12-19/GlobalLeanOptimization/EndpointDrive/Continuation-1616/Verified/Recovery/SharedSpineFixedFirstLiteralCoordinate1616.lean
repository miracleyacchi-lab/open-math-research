import SharedSpineShiftBlockFixedFirstRows
import SharedSpineFixedPLiteralDirectness

namespace RectangularH3.SharedSpine
open Module Matrix LinearMap
variable {K D V : Type} [Field K] [DecidableEq D]
  [AddCommGroup V] [Module K V]

/-- The same old basis evaluation, separated from the scalar row argument. -/
theorem fixed_first_literal_coordinate1616
    (n : D → ℕ) (e : V ≃ₗ[K] BatchCoreInput K n)
    (lam : K) (g g' : D) (j : Fin (n g+1)) :
    ((fixedFirstLiteralFrame n e lam g').comp (LinearMap.inl K V (D → K)))
      (e.symm (Pi.single g (Pi.single j 1))) =
        if g' = g then lam ^ j.val else 0 := by
  classical
  let w : BatchCoreInput K n := Pi.single g (Pi.single j 1)
  change batchLiteralCovector n lam g' ((batchCoreSplit n).symm (e (e.symm w),0)) = _
  rw [e.apply_symm_apply, ← batchCoreSplit_F0 n w,LinearEquiv.symm_apply_apply]
  by_cases hg : g' = g
  · subst g'
    simp [batchLiteralCovector,batchCoreF0,blockF0,w,Fintype.linearCombination_apply_single]
  · simp [batchLiteralCovector,batchCoreF0,w,hg]

#print axioms fixed_first_literal_coordinate1616
end RectangularH3.SharedSpine
