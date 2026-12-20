import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Submodule.Lattice

namespace RectangularH3.LowDeficit.BAND

/-- An exact reparametrization of all old solutions and new variables induces an
exact reparametrization of the next kernel. Neither the live-coordinate readout
nor each retired projected component has to be injective. -/
noncomputable def transportKernel
    {K V X Y : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y]
    (e : V ≃ₗ[K] X) (A : X →ₗ[K] Y) :
    LinearMap.ker (A.comp e.toLinearMap) ≃ₗ[K] LinearMap.ker A where
  toFun x := ⟨e x.val, x.property⟩
  invFun x := ⟨e.symm x.val, by change A (e (e.symm x.val)) = 0; simpa only [e.apply_symm_apply] using (LinearMap.mem_ker.mp x.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)
  map_smul' a x := Subtype.ext (e.map_smul a x.val)

/-- Consume a checked *complete*, independent basis of the compact kernel.
Independence alone or agreement of dimensions without containment is not enough. -/
noncomputable def nextSolutions
    {K V X Y B : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup B] [Module K B]
    (e : V ≃ₗ[K] X) (A : X →ₗ[K] Y)
    (basis : B ≃ₗ[K] LinearMap.ker (A.comp e.toLinearMap)) :
    B ≃ₗ[K] LinearMap.ker A :=
  basis.trans (transportKernel e A)

/-- Only the zero dimension of the exact accumulated solution space permits
concluding full column rank of the actual equations. -/
theorem terminal_injective
    {K X Y B : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup B] [Module K B] [Subsingleton B]
    (A : X →ₗ[K] Y) (e : B ≃ₗ[K] LinearMap.ker A) :
    Function.Injective A := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have h : e.symm ⟨x, hx⟩ = e.symm (0 : LinearMap.ker A) :=
    Subsingleton.elim _ _
  have h' := e.symm.injective h
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val h'

end RectangularH3.LowDeficit.BAND

#print axioms RectangularH3.LowDeficit.BAND.transportKernel
#print axioms RectangularH3.LowDeficit.BAND.nextSolutions
#print axioms RectangularH3.LowDeficit.BAND.terminal_injective
