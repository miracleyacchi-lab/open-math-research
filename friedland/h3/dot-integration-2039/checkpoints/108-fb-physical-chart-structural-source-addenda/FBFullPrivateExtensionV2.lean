import Mathlib.LinearAlgebra.Matrix.ToLin

/- True private-label inclusion into the complete record chart. A genuine
   private arm changes one literal row, whereas shared crossings remain
   the fixed marked-coordinate products. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K C E R P O : Type*} [CommRing K] [Fintype C] [Fintype R] [Fintype P] [DecidableEq R]

def privateInc (priv:P↪R) : Matrix R P K :=fun r p=>if r=priv p then 1 else 0

/-- Restrict record product coefficients to exactly their private labels. -/
omit [Fintype C] [Fintype P] in
theorem privateInc_transpose_mul (priv:P↪R) (rad:Matrix R O K) :
    (privateInc (K:=K) priv).transpose*rad=rad.submatrix priv id := by
  classical
  ext p o
  simp only [Matrix.mul_apply,Matrix.transpose_apply,privateInc,Matrix.submatrix_apply,id_eq]
  rw [Finset.sum_eq_single (priv p)]
  · simp
  · intro r _ hr; simp [hr]
  · simp

/-- Extend actual private velocities by zero at all shared cells. The
    negative sign is exactly that used by the original correction sum. -/
omit [Fintype C] [Fintype R] in
theorem private_extension_value (priv:P↪R) (V:Matrix C P K) (c:C) (p:P) :
    (-(V*(privateInc (K:=K) priv).transpose)) c (priv p) = -V c p := by
  classical
  simp only [Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,privateInc]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    have h:priv p≠priv q:=fun eq=>hq ((priv.injective eq).symm)
    simp [h]
  · simp

omit [Fintype C] [Fintype R] in
theorem shared_extension_zero (priv:P↪R) (V:Matrix C P K) (c:C) (r:R)
    (shared:∀ p,priv p≠r) :
    (-(V*(privateInc (K:=K) priv).transpose)) c r=0 := by
  classical
  simp only [Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,privateInc]
  have z:(∑ p:P,V c p*(if r=priv p then 1 else 0))=0 := by
    apply Finset.sum_eq_zero
    intro p _
    simp [Ne.symm (shared p)]
  rw [z,neg_zero]

/-- With the actual extension W, the negative private motion term in the
    global residual is exactly the positive private correction from the
    local augmented interpolation. -/
theorem private_correction_exact (priv:P↪R) (V:Matrix C P K) (F0:Matrix E C K) (rad:Matrix R O K) :
    -(F0*(-(V*(privateInc (K:=K) priv).transpose)))*rad =
      (F0*V)*(rad.submatrix priv id) := by
  rw [Matrix.mul_neg,neg_neg,←Matrix.mul_assoc F0 V,
    Matrix.mul_assoc,privateInc_transpose_mul]

#print axioms privateInc_transpose_mul
#print axioms private_extension_value
#print axioms shared_extension_zero
#print axioms private_correction_exact
end RectangularH3.FBOriginalV24
