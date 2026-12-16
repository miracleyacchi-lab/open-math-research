import MixedMarkKernel
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.OneSided

/-- The spare changes precisely along the same derivative coefficient
as the D-coordinate. Thus ε does not change the invertible non-D
system: the unknown that couples to its fixed extra column is μ. -/
theorem mixed_mark_fixed_blocks {T U V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (M : (T → ℂ) →ₗ[ℂ] U) (N : (T → ℂ) →ₗ[ℂ] V)
    (hM : Function.Injective M) (hN : Function.Injective N)
    (d : U) (e : V) (u x y : T → ℂ) (i : T)
    (hu : M u = -d) (hun : u i ≠ 0)
    (δ ν lamD lamC : ℂ) (hl : lamD ≠ lamC)
    (hx : M x + (δ+x i) • d=0) (hy : N y + ν • e=0)
    (h0 : (δ+x i)+ν=0) (h1 : lamD*δ+lamC*x i+lamD*ν=0) :
    x=0 ∧ y=0 ∧ δ=0 ∧ ν=0 := by
  let μ := δ+x i
  have heq : x = μ • u := by
    apply hM
    rw [map_smul,hu,smul_neg]
    exact add_eq_zero_iff_eq_neg.mp hx
  have hi : x i = μ * u i := congrFun heq i
  have hprod : ((lamC-lamD)*u i)*μ=0 := by
    dsimp only [μ] at hi
    linear_combination h1 - lamD*h0 - (lamC-lamD)*hi
  have hm : μ=0 := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hl)) hun)
  have hzero : x=0 := by rw [heq,hm,zero_smul]
  have hn : ν=0 := by
    change μ+ν=0 at h0
    simpa [hm] using h0
  have hd : δ=0 := by
    have he : δ+x i=0 := hm
    simpa [hzero] using he
  refine ⟨hzero, hN ?_, hd, hn⟩
  simpa [hn] using hy

#print axioms mixed_mark_fixed_blocks
end RectangularH3.OneSided
