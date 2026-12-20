import BandExactKernelStep
import ProjectedTangent
import Mathlib.LinearAlgebra.Matrix.Rank

namespace RectangularH3.LowDeficit.BAND

open Matrix
open scoped Matrix

/-- Use the exact front kernel parametrization and the proved terminal test on
the residual coefficients; the elimination does not make the front vanish for
arbitrary literal covectors. -/
theorem injective_of_exact_front_residual
    {K X F R B : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup F] [Module K F]
    [AddCommGroup R] [Module K R] [AddCommGroup B] [Module K B]
    (front : X →ₗ[K] F) (residual : X →ₗ[K] R)
    (e : B ≃ₗ[K] LinearMap.ker front)
    (h : Function.Injective (fun b : B => residual (e b).val)) :
    Function.Injective (front.prod residual) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hh := LinearMap.mem_ker.mp hx
  have hf : front x = 0 := congrArg (fun p : F × R => p.1) hh
  have hr : residual x = 0 := congrArg (fun p : F × R => p.2) hh
  let s : LinearMap.ker front := ⟨x, LinearMap.mem_ker.mpr hf⟩
  have hz : residual s.val = residual (0 : LinearMap.ker front).val :=
    hr.trans residual.map_zero.symm
  have he : e.symm s = e.symm 0 :=
    h (by simpa only [e.apply_symm_apply] using hz)
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val (e.symm.injective he)

/-- A rectangular matrix is onto if the *literal* transpose map has no
kernel. The proof uses equality of row and column rank over a field. -/
theorem mulVec_surjective_of_transpose_injective
    {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) (h : Function.Injective (Mᵀ).mulVec) :
    Function.Surjective M.mulVec := by
  classical
  change Function.Surjective M.mulVecLin
  change Function.Injective (Mᵀ).mulVecLin at h
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change M.rank = Module.finrank K (I → K)
  rw [← Matrix.rank_transpose M]
  exact LinearMap.finrank_range_of_inj h

/-- Pass the verified zero conormal of one actual modular tangent matrix to
the existing integer-representative and bounded-grid proof. Modular
elimination bases are never cast as characteristic-zero kernels. -/
theorem grid_of_mod_literal_zero_conormal
    {a b c r p : Nat} [Fact p.Prime]
    (x : Fin r → Fin a → ZMod p) (y : Fin r → Fin b → ZMod p)
    (z : Fin r → Fin c → ZMod p)
    (h : Function.Injective ((tangentMatrix x y z)ᵀ).mulVec) :
    GridSpan a b c r :=
  grid_of_complex <| complexSpan_of_mod_tangent x y z
    (mulVec_surjective_of_transpose_injective _ h)

end RectangularH3.LowDeficit.BAND

#print axioms RectangularH3.LowDeficit.BAND.injective_of_exact_front_residual
#print axioms RectangularH3.LowDeficit.BAND.grid_of_mod_literal_zero_conormal
