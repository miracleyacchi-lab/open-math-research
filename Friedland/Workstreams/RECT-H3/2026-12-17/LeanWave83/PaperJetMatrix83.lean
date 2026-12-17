import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Exact algebraic first jets of polynomial matrix arcs. -/
namespace RectangularH3.Paper
open Matrix Polynomial
open scoped Polynomial
variable {K I J P : Type*} [Field K] [Fintype P]

noncomputable def jet0Mat83 (A : Matrix I J K[X]) : Matrix I J K :=
  A.map (evalRingHom 0)

noncomputable def jet1Mat83 (A : Matrix I J K[X]) : Matrix I J K :=
  A.map fun p => p.derivative.eval 0

theorem jet0_mul83 (A : Matrix I P K[X]) (B : Matrix P J K[X]) :
    jet0Mat83 (A*B) = jet0Mat83 A * jet0Mat83 B :=
  Matrix.map_mul

theorem jet1_mul83 (A : Matrix I P K[X]) (B : Matrix P J K[X]) :
    jet1Mat83 (A*B) = jet1Mat83 A * jet0Mat83 B + jet0Mat83 A * jet1Mat83 B := by
  apply Matrix.ext
  intro i j
  change (∑ k, A i k * B k j).derivative.eval 0 =
    (∑ k, (A i k).derivative.eval 0 * (B k j).eval 0) +
    (∑ k, (A i k).eval 0 * (B k j).derivative.eval 0)
  simp only [derivative_sum, eval_finsetSum, derivative_mul, eval_add, eval_mul,
    Finset.sum_add_distrib]

omit [Fintype P] in
theorem jet0_add83 (A B : Matrix I J K[X]) : jet0Mat83 (A+B)=jet0Mat83 A+jet0Mat83 B := by
  apply Matrix.ext; intro i j
  exact map_add (evalRingHom 0) (A i j) (B i j)

omit [Fintype P] in
theorem jet1_add83 (A B : Matrix I J K[X]) : jet1Mat83 (A+B)=jet1Mat83 A+jet1Mat83 B := by
  apply Matrix.ext; intro i j
  exact (congrArg (evalRingHom 0) (derivative_add (f := A i j) (g := B i j))).trans
    (map_add (evalRingHom 0) _ _)

noncomputable def affineMat83 (F U : Matrix I J K) : Matrix I J K[X] :=
  Matrix.of fun i j => C (F i j) + X * C (U i j)

omit [Fintype P] in
theorem affine_jets83 (F U : Matrix I J K) :
    jet0Mat83 (affineMat83 F U)=F ∧ jet1Mat83 (affineMat83 F U)=U := by
  constructor <;> apply Matrix.ext <;> intro i j <;> simp [affineMat83,jet0Mat83,jet1Mat83,derivative_mul]

#print axioms jet1_mul83
#print axioms affine_jets83
end RectangularH3.Paper
