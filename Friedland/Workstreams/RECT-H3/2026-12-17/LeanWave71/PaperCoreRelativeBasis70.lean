import PaperSplitEigenbasis70
import Mathlib.LinearAlgebra.Matrix.Adjugate
open scoped Matrix
namespace RectangularH3.Paper
open Module
section
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem relative_basis70 (A B C : Matrix I I K) (ha : A.det ≠ 0)
    (hs : (A.adjugate * (C-B)).charpoly.Splits)
    (hp : (A.adjugate * (C-B)).charpoly.Separable) :
    ∃ (b : Basis I K (I → K)) (mu : I → K),
      ∀ j, C *ᵥ (b j) - B *ᵥ (b j) = mu j • (A *ᵥ (b j)) := by
  obtain ⟨b,nu,_,hb⟩ := matrix_eigenbasis_of_split_separable70 (A.adjugate * (C-B)) hs hp
  refine ⟨b,fun j => nu j / A.det,fun j => ?_⟩
  have hmult : A * (A.adjugate * (C-B)) = A.det • (C-B) := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have h : A.det • ((C-B) *ᵥ b j) = nu j • (A *ᵥ b j) := by
    calc
      _ = (A * (A.adjugate * (C-B))) *ᵥ b j := by rw [hmult,Matrix.smul_mulVec]
      _ = A *ᵥ ((A.adjugate * (C-B)) *ᵥ b j) := by rw [Matrix.mulVec_mulVec]
      _ = _ := by rw [hb j,Matrix.mulVec_smul]
  rw [← Matrix.sub_mulVec]
  calc
    _ = A.det⁻¹ • (A.det • ((C-B) *ᵥ b j)) := (inv_smul_smul₀ ha _).symm
    _ = A.det⁻¹ • (nu j • (A *ᵥ b j)) := congrArg (A.det⁻¹ • ·) h
    _ = _ := by
      simp only [smul_smul, div_eq_mul_inv]
      rw [mul_comm A.det⁻¹ (nu j)]
end
#print axioms relative_basis70
end RectangularH3.Paper
