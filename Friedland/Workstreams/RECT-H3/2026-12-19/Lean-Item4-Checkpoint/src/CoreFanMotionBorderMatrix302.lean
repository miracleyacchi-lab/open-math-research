import CoreFanMotionReadout293
import Mathlib.Data.Matrix.Block

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K R V U : Type*} [Field K] [Fintype V] (H : (U × U) → V → K)
  (X : Matrix V U K) (i : R)

/-- Border with literal word tests WᵀX and Hessian read from the same
labelled column of W, in the order (test, Hessian) × (velocity, multiplier). -/
def wordBorder302 (W : Matrix V R K) : Matrix (R ⊕ U) (U ⊕ R) K :=
  let D := W.transpose * X
  let B := Matrix.of fun u v => ∑ k, H (u,v) k * W k i
  Matrix.fromBlocks D 0 B (-D.transpose)

def polynomialWordBorder302 (W : Matrix V R K[X]) : Matrix (R ⊕ U) (U ⊕ R) K[X] :=
  let D := W.transpose * X.map Polynomial.C
  let B := Matrix.of fun u v => ∑ k, C (H (u,v) k) * W k i
  Matrix.fromBlocks D 0 B (-D.transpose)

theorem wordBorder_eval302 (W : Matrix V R K[X]) (t : K) :
    atParam (polynomialWordBorder302 H X i W) t=wordBorder302 H X i (atParam W t) := by
  apply Matrix.ext
  rintro (r|u) (v|j) <;>
    simp [wordBorder302,polynomialWordBorder302,atParam,Matrix.mul_apply,
      Polynomial.eval_finsetSum]

theorem wordBorder_coeff302 (W : Matrix V R K[X]) (n : ℕ) :
    pCoeff n (polynomialWordBorder302 H X i W)=wordBorder302 H X i (pCoeff n W) := by
  apply Matrix.ext
  rintro (r|u) (v|j) <;>
    simp [wordBorder302,polynomialWordBorder302,pCoeff,Matrix.mul_apply,
      Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_mul_C]

theorem wordBorder_add_scale302 (W V' : Matrix V R K) (s : K) :
    wordBorder302 H X i (s • W+V')=s • wordBorder302 H X i W+wordBorder302 H X i V' := by
  apply Matrix.ext
  rintro (r|u) (v|j) <;>
    simp [wordBorder302,Matrix.mul_apply,Finset.sum_add_distrib,Finset.mul_sum,
      add_mul,mul_add,smul_eq_mul, mul_left_comm, mul_assoc, add_comm]

theorem wordBorder_first302 (W : Matrix V R K[X]) (V' : Matrix V R K) (s : K)
    (h : pCoeff 1 W=s • atParam W 0+V') :
    pCoeff 1 (polynomialWordBorder302 H X i W)=
      s • atParam (polynomialWordBorder302 H X i W) 0+wordBorder302 H X i V' := by
  rw [wordBorder_coeff302,h,wordBorder_add_scale302,wordBorder_eval302]

/-- The pair readout forgets the multiplier. Every literal word
column annihilates its entire image from the actual bordered kernel. -/
theorem wordBorder_support_le302 [Fintype U] [Fintype R] [DecidableEq V]
    (W : Matrix V R K) :
    LinearMap.range ((dotProductEquiv K V).toLinearMap.comp W.mulVecLin) ≤
      ((LinearMap.ker (wordBorder302 H X i W).mulVecLin).map
        (X.mulVecLin.comp (LinearMap.funLeft K K (Sum.inl : U → U ⊕ R)))).dualAnnihilator := by
  rintro _ ⟨w,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨v,hv,rfl⟩
  have htop : W.transpose *ᵥ (X *ᵥ (fun u => v (Sum.inl u)))=0 := by
    funext r
    have hh := congrFun (LinearMap.mem_ker.mp hv) (Sum.inl r)
    rw [Matrix.mulVec_mulVec]
    simpa [wordBorder302, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hh
  change (W *ᵥ w) ⬝ᵥ (X *ᵥ (fun u => v (Sum.inl u))) = 0
  rw [dotProduct_comm, dotProduct_mulVec]
  have he := Matrix.vecMul_transpose W.transpose (X *ᵥ (fun u => v (Sum.inl u)))
  rw [Matrix.transpose_transpose] at he
  rw [he,htop,zero_dotProduct]

#print axioms wordBorder_first302
#print axioms wordBorder_support_le302
end
end RectangularH3.Projective.MotionLift
