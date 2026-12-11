import Mathlib

/-! Diagonal transport of the retained local matrices; staged helper, not yet compiled. -/
namespace ResearchVerification.Friedland.SquareH2.TorusLocalTransport
open Matrix
open scoped BigOperators

theorem scaled_kernel {K : Type} [Field K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (u : Fin m → K) (d : Fin n → K)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i j, B i j = u i * A i j * d j)
    (v : Fin n → K) (hv : B.mulVec v = 0) :
    A.mulVec (fun j => d j * v j) = 0 := by
  funext i
  have h : u i * A.mulVec (fun j => d j * v j) i = 0 := by
    calc
      _ = B.mulVec v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [he i j]
        ring
      _ = 0 := congrFun hv i
  exact (mul_eq_zero.mp h).resolve_left (hu i)

/-- Row combinations can be checked once on the base matrix. -/
theorem residual_transport {K : Type} [Field K] {m n t : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin t) (Fin m) K)
    (R : Matrix (Fin t) (Fin n) K) (u : Fin m → K) (d : Fin n → K)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i j, B i j = u i * A i j * d j)
    (hQ : Q * A = R) (v : Fin n → K) (hv : B.mulVec v = 0) :
    R.mulVec (fun j => d j * v j) = 0 := by
  have h := scaled_kernel A B u d hu he v hv
  have hh := congrArg Q.mulVec h
  rw [Matrix.mulVec_mulVec, hQ, Matrix.mulVec_zero] at hh
  exact hh

#print axioms scaled_kernel
#print axioms residual_transport
end ResearchVerification.Friedland.SquareH2.TorusLocalTransport
