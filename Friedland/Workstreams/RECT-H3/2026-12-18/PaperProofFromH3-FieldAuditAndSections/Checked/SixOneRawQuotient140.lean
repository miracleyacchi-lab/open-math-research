import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A target quotient from the literal common raw owner labels: the
adjugate formula is polynomial, and on the nonzero minor chart its kernel
is exactly the span of those owner labels. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {R S F : Type*} [CommRing R] [CommRing S] [Field F]
variable {I J : Type*} [Fintype J] [DecidableEq J]

def rawQuotient (A : Matrix I J R) (B : Matrix J J R)
    (x : I → R) (y : J → R) : I → R :=
  B.det • x - (A*B.adjugate).mulVec y

theorem rawQuotient_owner (A : Matrix I J R) (B : Matrix J J R) (u : J → R) :
    rawQuotient A B (A.mulVec u) (B.mulVec u)=0 := by
  unfold rawQuotient
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mulVec,sub_self]

theorem rawQuotient_surjective (A : Matrix I J F) (B : Matrix J J F) (hB : B.det≠0) :
    Function.Surjective (fun xy : (I → F) × (J → F) => rawQuotient A B xy.1 xy.2) := by
  intro z
  refine ⟨(B.det⁻¹ • z,0),?_⟩
  simp [rawQuotient,smul_smul,mul_inv_cancel₀ hB]

theorem rawQuotient_kernel_iff (A : Matrix I J F) (B : Matrix J J F) (hB : B.det≠0)
    (x : I → F) (y : J → F) :
    rawQuotient A B x y=0 ↔ ∃ u,A.mulVec u=x ∧ B.mulVec u=y := by
  constructor
  · intro h
    let u := B.det⁻¹ • B.adjugate.mulVec y
    have hu : B.mulVec u=y := by
      rw [show u=_ from rfl,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_adjugate,
        Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,inv_mul_cancel₀ hB,one_smul]
    refine ⟨u,?_ ,hu⟩
    have hh : B.det • x=(A*B.adjugate).mulVec y := sub_eq_zero.mp h
    rw [show u=_ from rfl,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← hh,smul_smul,
      inv_mul_cancel₀ hB,one_smul]
  · rintro ⟨u,rfl,rfl⟩
    exact rawQuotient_owner A B u

theorem rawQuotient_map (A : Matrix I J R) (B : Matrix J J R) (x : I → R) (y : J → R)
    (φ : R →+* S) :
    rawQuotient (A.map φ) (B.map φ) (φ ∘ x) (φ ∘ y) = φ ∘ rawQuotient A B x y := by
  funext i
  have ha : (B.map φ).adjugate=B.adjugate.map φ := (RingHom.map_adjugate φ B).symm
  have hd : (B.map φ).det=φ B.det := (RingHom.map_det φ B).symm
  simp only [rawQuotient,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    map_sub,map_mul,ha,hd,← Matrix.map_mul,Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum]

#print axioms rawQuotient_owner
#print axioms rawQuotient_kernel_iff
#print axioms rawQuotient_map
end
end RectangularH3.FirstAxes.SixOne
