import CyclicTangentLiteral2258
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace RectangularH3.G29OneTarget
open scoped BigOperators TensorProduct
open LinearMap

section
variable {Y Z YQ ZQ : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable [AddCommGroup YQ] [Module ℂ YQ] [AddCommGroup ZQ] [Module ℂ ZQ]

/-- Original quotient kernel, not just a dimension count: the two strips
are the complete kernel of the product of the physical receiver quotients. -/
theorem tensor_head_contains_exact_ker2320
    (P : Y →ₗ[ℂ] YQ) (Q : Z →ₗ[ℂ] ZQ)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q)
    (S : Submodule ℂ (Y ⊗[ℂ] Z))
    (hY : ∀ y ∈ P.ker, ∀ z : Z, y ⊗ₜ[ℂ] z ∈ S)
    (hZ : ∀ z ∈ Q.ker, ∀ y : Y, y ⊗ₜ[ℂ] z ∈ S) :
    (TensorProduct.map P Q).ker ≤ S := by
  rw [TensorProduct.map_ker P.exact_subtype_ker_map hP Q.exact_subtype_ker_map hQ]
  apply sup_le
  · rintro v ⟨w,rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact S.zero_mem
    | tmul y z => exact hZ z.val z.property y
    | add u v hu hv => rw [map_add]; exact S.add_mem hu hv
  · rintro v ⟨w,rfl⟩
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact S.zero_mem
    | tmul y z => exact hY y.val y.property z
    | add u v hu hv => rw [map_add]; exact S.add_mem hu hv

/-- Own Y bank and predecessor Y bank span together. A predecessor Z
column paired with the predecessor bank already has its missing
directions in the own-Y strip; the whole predecessor-Z strip follows. -/
theorem predecessor_strip_complete2320 {I J : Type*}
    (yOwn : I → Y) (yPrev : J → Y) (zPrev : Z)
    (hspan : Submodule.span ℂ (Set.range (Sum.elim yOwn yPrev)) = ⊤)
    (S : Submodule ℂ (Y ⊗[ℂ] Z))
    (hOwn : ∀ i, yOwn i ⊗ₜ[ℂ] zPrev ∈ S)
    (hPrev : ∀ j, yPrev j ⊗ₜ[ℂ] zPrev ∈ S) :
    ∀ y : Y, y ⊗ₜ[ℂ] zPrev ∈ S := by
  let C := (TensorProduct.mk ℂ Y Z).flip zPrev
  have hh : Submodule.span ℂ (Set.range (Sum.elim yOwn yPrev)) ≤ S.comap C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i|j
    · exact hOwn i
    · exact hPrev j
  rw [hspan] at hh
  intro y
  exact hh Submodule.mem_top

/-- The honest two-axis quotient is onto. This and the kernel identity
are used as geometry; the dimensions are not used as rank certificates. -/
theorem tensor_quotient_onto2320 (P : Y →ₗ[ℂ] YQ) (Q : Z →ₗ[ℂ] ZQ)
    (hP : Function.Surjective P) (hQ : Function.Surjective Q) :
    Function.Surjective (TensorProduct.map P Q) :=
  TensorProduct.map_surjective hP hQ
end

noncomputable def physicalPairCoordinates2320 (b c : ℕ) :
    (Fin b → ℂ) ⊗[ℂ] (Fin c → ℂ) ≃ₗ[ℂ] (Fin b × Fin c → ℂ) :=
  ((Pi.basisFun ℂ (Fin b)).tensorProduct (Pi.basisFun ℂ (Fin c))).equivFun

theorem physical_pair_coordinates_tmul2320 {b c : ℕ} (y : Fin b → ℂ) (z : Fin c → ℂ)
    (p : Fin b × Fin c) :
    physicalPairCoordinates2320 b c (y ⊗ₜ[ℂ] z) p = y p.1 * z p.2 := by
  rcases p with ⟨i,j⟩
  simp [physicalPairCoordinates2320, Module.Basis.equivFun_apply, smul_eq_mul, mul_comm]

#print axioms tensor_head_contains_exact_ker2320
#print axioms predecessor_strip_complete2320
#print axioms tensor_quotient_onto2320
#print axioms physical_pair_coordinates_tmul2320

end RectangularH3.G29OneTarget
