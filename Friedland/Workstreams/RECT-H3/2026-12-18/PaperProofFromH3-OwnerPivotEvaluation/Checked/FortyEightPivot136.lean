import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RectangularH3.FortyEight
open Matrix
open scoped Matrix
noncomputable section
variable {F P Q : Type*} [Field F] [Fintype P] [DecidableEq P] [Fintype Q]

def pivotParam136 (A : Matrix P P F) (B : Matrix P Q F) :
    (Q → F) →ₗ[F] (P → F) × (Q → F) :=
  (-(A.adjugate * B).mulVecLin).prod (A.det • LinearMap.id)

def ownerBlock136 (A : Matrix P P F) (B : Matrix P Q F) :
    ((P → F) × (Q → F)) →ₗ[F] (P → F) :=
  A.mulVecLin.coprod B.mulVecLin

theorem pivotParam_injective136 (A : Matrix P P F) (B : Matrix P Q F)
    (hd : A.det ≠ 0) : Function.Injective (pivotParam136 A B) := by
  intro u v h
  funext j
  have hh := congrFun (congrArg Prod.snd h) j
  change A.det * u j = A.det * v j at hh
  exact mul_left_cancel₀ hd hh

theorem pivotParam_ker136 (A : Matrix P P F) (B : Matrix P Q F)
    (hd : A.det ≠ 0) :
    LinearMap.range (pivotParam136 A B) = LinearMap.ker (ownerBlock136 A B) := by
  ext z
  obtain ⟨p,q⟩ := z
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨t,ht⟩
    rw [← ht]
    change A *ᵥ (-((A.adjugate * B) *ᵥ t)) + B *ᵥ (A.det • t) = 0
    rw [mulVec_neg, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc A A.adjugate B, mul_adjugate,
      smul_mul, Matrix.one_mul, smul_mulVec, neg_add_cancel]
  · intro h
    change A *ᵥ p + B *ᵥ q = 0 at h
    have hh := congrArg (fun w => A.adjugate *ᵥ w) h
    rw [mulVec_add, mulVec_zero, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec] at hh
    rw [mulVec_mulVec q A.adjugate B] at hh
    have he : -((A.adjugate * B) *ᵥ q) = A.det • p :=
      neg_eq_iff_add_eq_zero.mpr (by simpa only [add_comm] using hh)
    refine ⟨A.det⁻¹ • q, Prod.ext ?_ ?_⟩
    · change -((A.adjugate * B) *ᵥ (A.det⁻¹ • q)) = p
      rw [mulVec_smul, ← smul_neg, he, smul_smul, inv_mul_cancel₀ hd, one_smul]
    · change A.det • (A.det⁻¹ • q) = q
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul]

#print axioms pivotParam_injective136
#print axioms pivotParam_ker136
end
end RectangularH3.FortyEight
