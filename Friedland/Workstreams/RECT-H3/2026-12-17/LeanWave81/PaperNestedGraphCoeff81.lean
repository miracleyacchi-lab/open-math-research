import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Mul

open scoped BigOperators
namespace RectangularH3.Paper
section
variable {K σ Z G E : Type*} [CommSemiring K] [Fintype Z] [Fintype E]

def graphMatrix81 {I J R : Type*} [Zero R] [One R] [DecidableEq I]
    (M : Matrix J I R) : Matrix (Sum I J) I R :=
  fun i j => Sum.elim (fun k => if k=j then 1 else 0) (fun k => M k j) i

noncomputable def nestCoeff81 (A : Matrix E Z (MvPolynomial σ K))
    (B : Matrix Z G (MvPolynomial σ K)) : Matrix E G (MvPolynomial σ K) := A*B

theorem graphMatrix_map81 {I J R T : Type*} [Semiring R] [Semiring T] [DecidableEq I]
    (M : Matrix J I R) (f : R →+* T) :
    (graphMatrix81 M).map f = graphMatrix81 (M.map f) := by
  ext i j
  rcases i with i|i
  · by_cases h : i=j <;> simp [graphMatrix81,h]
  · rfl

omit [Fintype E] in
theorem nestCoeff_eval81 (A : Matrix E Z (MvPolynomial σ K))
    (B : Matrix Z G (MvPolynomial σ K)) (v : σ → K) :
    (nestCoeff81 A B).map (MvPolynomial.eval v) =
    A.map (MvPolynomial.eval v) * B.map (MvPolynomial.eval v) := by
  change (A*B).map (MvPolynomial.eval v) = _
  exact Matrix.map_mul

noncomputable def cellTest81 (A : Matrix E Z (MvPolynomial σ K))
    (B : Matrix Z G (MvPolynomial σ K)) (x : E → MvPolynomial σ K) (j : G) :
    MvPolynomial σ K := ∑ i, x i * nestCoeff81 A B i j

theorem cellTest_eval81 (A : Matrix E Z (MvPolynomial σ K))
    (B : Matrix Z G (MvPolynomial σ K)) (x : E → MvPolynomial σ K) (v : σ → K) (j : G) :
    MvPolynomial.eval v (cellTest81 A B x j) =
    ∑ i, MvPolynomial.eval v (x i) *
      (A.map (MvPolynomial.eval v) * B.map (MvPolynomial.eval v)) i j := by
  rw [cellTest81,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  exact congrArg (MvPolynomial.eval v (x i) * ·)
    (congrArg (fun M : Matrix E G K => M i j) (nestCoeff_eval81 A B v))
end
#print axioms graphMatrix_map81
#print axioms cellTest_eval81
end RectangularH3.Paper
