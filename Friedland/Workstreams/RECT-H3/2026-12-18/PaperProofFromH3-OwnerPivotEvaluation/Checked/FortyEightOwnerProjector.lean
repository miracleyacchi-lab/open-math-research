import ContactOpen
import CorrelatedEvaluationArchive133
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
A polynomial parametrization of candidates in the annihilator of the
actual owner rows. The bilinear Gram matrix uses transpose, not conjugate
transpose. No inverse, full-rank, or positivity hypothesis is needed.
-/
namespace RectangularH3.FortyEight
open Matrix
open scoped Matrix
noncomputable section

variable {I J Q R S : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommRing R] [CommRing S]

def ownerProjector (A : Matrix I J R) : Matrix J J R :=
  (A*Aᵀ).det • (1 : Matrix J J R) - Aᵀ * (A*Aᵀ).adjugate * A

theorem projector_kills (A : Matrix I J R) :
    ownerProjector A * Aᵀ = 0 := by
  unfold ownerProjector
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,sub_self]

theorem candidates_kill (A : Matrix I J R) (F : Matrix Q J R) :
    F * ownerProjector A * Aᵀ = 0 := by
  rw [Matrix.mul_assoc,projector_kills,Matrix.mul_zero]

theorem projector_fixed (A : Matrix I J R) (F : Matrix Q J R)
    (ha : A*Aᵀ = 1) (hf : F*Aᵀ = 0) :
    F * ownerProjector A = F := by
  unfold ownerProjector
  rw [ha,Matrix.det_one,one_smul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hf,Matrix.zero_mul,Matrix.zero_mul,sub_zero]

theorem projector_map (g : R →+* S) (A : Matrix I J R) :
    (ownerProjector A).map g = ownerProjector (A.map g) := by
  have D : g (A*Aᵀ).det = (A.map g*(A.map g)ᵀ).det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul]; rfl
  have H : ((A*Aᵀ).adjugate).map g = (A.map g*(A.map g)ᵀ).adjugate := by
    rw [← RingHom.mapMatrix_apply,RingHom.map_adjugate,RingHom.mapMatrix_apply,Matrix.map_mul]
    rfl
  have hc : ((A*Aᵀ).det • (1 : Matrix J J R)).map g =
      (A.map g*(A.map g)ᵀ).det • (1 : Matrix J J S) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.smul_apply, h,D]
  unfold ownerProjector
  rw [Matrix.map_sub, hc, Matrix.map_mul,Matrix.map_mul,H]
  · rfl
  · exact map_sub g

#print axioms projector_kills
#print axioms projector_fixed
#print axioms projector_map
end
end RectangularH3.FortyEight
