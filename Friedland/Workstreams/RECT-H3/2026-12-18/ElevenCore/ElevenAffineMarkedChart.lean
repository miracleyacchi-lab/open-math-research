import ElevenActualLocalBridge

namespace RectangularH3.ElevenCore

/-- An alternative to differentiating inverse graph coordinates:
prescribe the affine equation N = L P for the desired graph L.
When P is invertible this is exactly the graph condition. -/
theorem affine_graph_constraint
    {J K : Type*} [Fintype J] [DecidableEq J]
    (N L : Matrix K J ℂ) (P : Matrix J J ℂ)
    (hp : P.det ≠ 0) :
    N = L * P ↔ N * P⁻¹ = L := by
  letI : Invertible P.det := invertibleOfNonzero hp
  constructor
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv, Matrix.mul_one]
  · intro h
    calc
      N = (N * P⁻¹) * P := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul, Matrix.mul_one]
      _ = L * P := by rw [h]

/-- At L=0 the derivative in the original parameters is just DN.
This permits a parameter-dependent implicit-function proof using
polynomial equations rather than rational graph coordinates. -/
theorem affine_graph_constraint_expansion
    {J K : Type*} [Fintype J] [DecidableEq J]
    (N W L : Matrix K J ℂ) (U : Matrix J J ℂ) (t : ℂ) :
    (N + t • W) - (t • L) * (1 + t • U) =
      N + t • (W - L) - (t*t) • (L * U) := by
  simp [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_sub]
  abel

#print axioms affine_graph_constraint
#print axioms affine_graph_constraint_expansion

end RectangularH3.ElevenCore
