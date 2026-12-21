import ThirdG9G2FourVariation1139
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

namespace RectangularH3.ThirdG9
open Module
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- On the right-radical stratum y, with x₂ fixed outside the left radical,
the exact equations are the full right radical projection and the one
cross equation on z. The codomain is the actual image, not a proposed rank. -/
def g2RightRadicalConstraints (F : X →ₗ[K] Y →ₗ[K] K) (x₂ : X) :
    Y × Y →ₗ[K] LinearMap.range F.flip × K :=
  F.flip.rangeRestrict.prodMap (F x₂)

theorem g2_right_radical_constraints_kernel_iff (F : X →ₗ[K] Y →ₗ[K] K)
    (x₀ x₁ x₂ : X) (y z : Y) :
    g2RightRadicalConstraints F x₂ (y,z) = 0 ↔
      F.flip y = 0 ∧ g2FourRows F (x₀,x₁,x₂,y,z) = 0 := by
  change (F.flip.rangeRestrict y, F x₂ z) = (0,0) ↔ _
  constructor
  · intro h
    have hy : F.flip y = 0 := congrArg (fun p : LinearMap.range F.flip × K => (p.1 : X →ₗ[K] K)) h
    have hz : F x₂ z = 0 := congrArg Prod.snd h
    have hrs (x : X) : F x y = 0 := congrArg (fun L : X →ₗ[K] K => L x) hy
    exact ⟨hy, by simp [g2FourRows, hrs, hz]⟩
  · rintro ⟨hy,hrows⟩
    have hz : F x₂ z = 0 := congrArg (fun p : G2RowValue K => p.2.1) hrows
    exact Prod.ext (Subtype.ext hy) hz

private theorem g2_flip_range_surj (F : X →ₗ[K] Y →ₗ[K] K) :
    Function.Surjective F.flip.rangeRestrict := by
  intro u
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp u.property
  exact ⟨y,Subtype.ext hy⟩

theorem g2_right_radical_constraints_surj (F : X →ₗ[K] Y →ₗ[K] K)
    (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    Function.Surjective (g2RightRadicalConstraints F x₂) := by
  rintro ⟨u,v⟩
  obtain ⟨y,hy⟩ := g2_flip_range_surj F u
  let z := (v * (F x₂ g)⁻¹) • g
  have hz : F x₂ z = v := by
    change F x₂ ((v * (F x₂ g)⁻¹) • g) = v
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hg, mul_one]
  exact ⟨(y,z),Prod.ext hy hz⟩

private theorem quotient_finrank_product_of_actual_surj
    {P V : Type*} [AddCommGroup P] [Module K P] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (L : P →ₗ[K] V × K) (hs : Function.Surjective L) :
    finrank K (P ⧸ LinearMap.ker L) = finrank K V + 1 := by
  calc
    _ = finrank K (V × K) := (LinearMap.quotKerEquivOfSurjective L hs).finrank_eq
    _ = _ := by rw [Module.finrank_prod, Module.finrank_self]

/-- At fixed nonradical x₂ the right-radical stratum has precisely one
cross equation beyond the full right radical codimension. Thus a bilinear
rank-two form gives three, not four, conditions on this fibre. -/
theorem g2_right_radical_exact_codim [Module.Finite K Y]
    (F : X →ₗ[K] Y →ₗ[K] K) (x₂ : X) (g : Y) (hg : F x₂ g ≠ 0) :
    finrank K ((Y × Y) ⧸ LinearMap.ker (g2RightRadicalConstraints F x₂)) =
      finrank K (LinearMap.range F.flip) + 1 := by
  have hs := g2_right_radical_constraints_surj F x₂ g hg
  let hfin : Module.Finite K (LinearMap.range F.flip) := Module.Finite.range F.flip
  exact quotient_finrank_product_of_actual_surj (V := LinearMap.range F.flip)
    (g2RightRadicalConstraints F x₂) hs

#print axioms g2_right_radical_constraints_kernel_iff
#print axioms g2_right_radical_constraints_surj
#print axioms g2_right_radical_exact_codim
end RectangularH3.ThirdG9
