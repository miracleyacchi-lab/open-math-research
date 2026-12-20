import BandExactKernelStep

namespace RectangularH3.LowDeficit.BAND

/-- A concrete pivot/free split gives a complete kernel basis when the
pivot-coordinate map is injective and the actual equations factor through it.
The supplied equality is to the actual finite-field equations, not merely a
claimed rank or a chosen list of null vectors. -/
noncomputable def basis_of_pivot_free
    {K X P F Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup P] [Module K P]
    [AddCommGroup F] [Module K F] [AddCommGroup Y] [Module K Y]
    (A : X →ₗ[K] Y) (split : X ≃ₗ[K] P × F)
    (piv : P →ₗ[K] Y) (hp : Function.Injective piv)
    (hfact : ∀ x : X, A x = piv (split x).1) :
    F ≃ₗ[K] LinearMap.ker A where
  toFun f := ⟨split.symm (0, f), by
    change A (split.symm (0, f)) = 0
    rw [hfact, split.apply_symm_apply]
    exact piv.map_zero⟩
  invFun x := (split x.val).2
  left_inv f := by simp
  right_inv x := by
    apply Subtype.ext
    change split.symm (0, (split x.val).2) = x.val
    apply split.injective
    rw [split.apply_symm_apply]
    have hj : (split x.val).1 = 0 := by
      apply hp
      rw [← hfact, piv.map_zero]
      exact LinearMap.mem_ker.mp x.property
    exact Prod.ext (show (0 : P) = (split x.val).1 from hj.symm)
      (show (split x.val).2 = (split x.val).2 from rfl)
  map_add' f g := by
    apply Subtype.ext
    change split.symm (0, f+g) = split.symm (0, f) + split.symm (0, g)
    rw [← split.symm.map_add]
    simp
  map_smul' a f := by
    apply Subtype.ext
    change split.symm (0, a • f) = a • split.symm (0, f)
    rw [← split.symm.map_smul]
    simp

end RectangularH3.LowDeficit.BAND

#print axioms RectangularH3.LowDeficit.BAND.basis_of_pivot_free
