import ThirdG9G2FourVariation1139

namespace RectangularH3.ThirdG9
open Module

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- At fixed retained $y$, the left-radical case is controlled by the actual
left range and two scalar equations on the remaining distinct mark labels. -/
def g2LeftRadicalConstraints (F : X →ₗ[K] Y →ₗ[K] K) (y : Y) :
    (X × X) × X →ₗ[K] (K × K) × LinearMap.range F :=
  ((F.flip y).prodMap (F.flip y)).prodMap F.rangeRestrict

theorem g2_left_radical_constraints_kernel_iff (F : X →ₗ[K] Y →ₗ[K] K)
    (x₀ x₁ x₂ : X) (y z : Y) :
    g2LeftRadicalConstraints F y ((x₀,x₁),x₂) = 0 ↔
      F x₂ = 0 ∧ g2FourRows F (x₀,x₁,x₂,y,z) = 0 := by
  change ((F x₀ y, F x₁ y), F.rangeRestrict x₂) = ((0,0),0) ↔ _
  constructor
  · intro h
    have hx : F x₂ = 0 :=
      congrArg (fun p : (K × K) × LinearMap.range F => (p.2 : Y →ₗ[K] K)) h
    have h₀ : F x₀ y = 0 := congrArg (fun p : (K × K) × LinearMap.range F => p.1.1) h
    have h₁ : F x₁ y = 0 := congrArg (fun p : (K × K) × LinearMap.range F => p.1.2) h
    exact ⟨hx, by simp [g2FourRows, hx, h₀, h₁]⟩
  · rintro ⟨hx,h⟩
    have h₀ : F x₀ y = 0 := congrArg (fun p : G2RowValue K => p.1) h
    have h₁ : F x₁ y = 0 := congrArg (fun p : G2RowValue K => p.2.2.1) h
    exact Prod.ext (Prod.ext h₀ h₁) (Subtype.ext hx)

theorem g2_left_radical_constraints_surj (F : X →ₗ[K] Y →ₗ[K] K)
    (y : Y) (e : X) (he : F e y ≠ 0) :
    Function.Surjective (g2LeftRadicalConstraints F y) := by
  rintro ⟨⟨u,v⟩,q⟩
  obtain ⟨x₂,hx₂⟩ := LinearMap.mem_range.mp q.property
  have hw (w : K) : F ((w * (F e y)⁻¹) • e) y = w := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  exact ⟨(((u * (F e y)⁻¹) • e, (v * (F e y)⁻¹) • e),x₂),
    Prod.ext (Prod.ext (hw u) (hw v)) (Subtype.ext hx₂)⟩

#print axioms g2_left_radical_constraints_kernel_iff
#print axioms g2_left_radical_constraints_surj
end RectangularH3.ThirdG9
