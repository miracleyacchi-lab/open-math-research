import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Ring

namespace RectangularH3.ThirdG9

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- Nonradical G2 test: the four literal bilinear rows can be prescribed
with the retained label y fixed, given a genuine rank-two minor
through that right label. This is a chart construction, not the
required incidence codimension theorem on all charts. -/
theorem g2_actual_four_values (F : X →ₗ[K] Y →ₗ[K] K) (y : Y)
    (e₀ f₀ : X) (g₀ : Y) (hA : F e₀ y ≠ 0)
    (hD : F e₀ y * F f₀ g₀ - F f₀ y * F e₀ g₀ ≠ 0) :
    Function.Surjective (fun z : X × X × X × Y =>
      (F z.1 y, F z.2.2.1 z.2.2.2, F z.2.1 y, F z.2.2.1 y)) := by
  let A := F e₀ y
  let B := F f₀ y
  let D := A * F f₀ g₀ - B * F e₀ g₀
  let e : X := A⁻¹ • e₀
  let f : X := D⁻¹ • (A • f₀ - B • e₀)
  let g : Y := g₀ - F e g₀ • y
  have he : F e y = 1 := by
    change F (A⁻¹ • e₀) y = 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hA
  have hf : F f y = 0 := by
    dsimp [f]
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
    change D⁻¹*(A*B-B*A)=0
    ring
  have hfg₀ : F f g₀ = 1 := by
    dsimp [f]
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
    change D⁻¹*D=1
    exact inv_mul_cancel₀ hD
  have heg : F e g = 0 := by
    simp [g,smul_eq_mul,he]
  have hfg : F f g = 1 := by
    simp [g,smul_eq_mul,hf,hfg₀]
  rintro ⟨d0,d1,d2,d3⟩
  refine ⟨(d0•e,d2•e,d3•e+f,d1•g),?_⟩
  simp only [map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
    he,hf,heg,hfg,mul_zero,mul_one,zero_add,add_zero]

#print axioms g2_actual_four_values
end RectangularH3.ThirdG9
