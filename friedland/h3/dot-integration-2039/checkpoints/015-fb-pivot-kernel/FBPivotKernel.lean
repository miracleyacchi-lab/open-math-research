import Mathlib.LinearAlgebra.Matrix.ToLin

/- Exact pivot/free-kernel and identity-complement lemmas.
   Independent algebraic proof; strict/K still pending. -/

namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]
variable {N U W : Type*} [Fintype N] [Fintype U] [DecidableEq W]

/-- If a literal selected row square of A is onto and J is an actual
    annihilator with identity on the complementary coordinate labels,
    every vector killed by J is an A-column combination. No numerical
    rank inference or dimension-only approximation. -/
theorem kernel_of_literal_pivots
    (A : Matrix N U K) (J : Matrix W N K)
    (p : U ↪ N) (f : W ↪ N)
    (cover : ∀ n : N, (∃ u, p u = n) ∨ ∃ w, f w = n)
    (ann : J * A = 0)
    (identity : ∀ i j : W, J i (f j) = if i=j then 1 else 0)
    (onto : Function.Surjective (A.submatrix p id).mulVec) :
    ∀ x : N → K, J.mulVec x = 0 → ∃ v : U → K, A.mulVec v = x := by
  classical
  intro x hx
  obtain ⟨v,hv⟩ := onto (fun u => x (p u))
  let z : N → K := x - A.mulVec v
  have zeroP (u : U) : z (p u) = 0 := by
    have h := congrFun hv u
    change (∑ j, A (p u) j * v j) = x (p u) at h
    change x (p u) - A.mulVec v (p u) = 0
    change x (p u) - (∑ j, A (p u) j * v j) = 0
    rw [h, sub_self]
  have Jz : J.mulVec z = 0 := by
    dsimp only [z]
    rw [Matrix.mulVec_sub, hx, Matrix.mulVec_mulVec, ann, Matrix.zero_mulVec, sub_zero]
  have zeroF (w : W) : z (f w) = 0 := by
    have h := congrFun Jz w
    change (∑ n, J w n * z n) = 0 at h
    rw [Finset.sum_eq_single (f w)] at h
    · simpa [identity] using h
    · intro n _ ne
      rcases cover n with ⟨u,rfl⟩|⟨u,rfl⟩
      · rw [zeroP, mul_zero]
      · have neq : w ≠ u := by
          intro h'
          apply ne
          exact congrArg f h'.symm
        rw [identity, if_neg neq, zero_mul]
    · simp
  refine ⟨v, ?_⟩
  funext n
  have h : z n = 0 := by
    rcases cover n with ⟨u,rfl⟩|⟨w,rfl⟩
    · exact zeroP u
    · exact zeroF w
  change x n - A.mulVec v n = 0 at h
  exact (sub_eq_zero.mp h).symm

variable [Fintype W] [DecidableEq N]

/-- The identity on the actual complementary coordinates alone provides a
    direct right inverse of F.mulVec, without choosing abstract rank. -/
theorem onto_of_literal_free (F : Matrix W N K) (f : W ↪ N)
    (identity : ∀ i j : W, F i (f j) = if i=j then 1 else 0) :
    Function.Surjective F.mulVec := by
  classical
  intro y
  refine ⟨∑ w, Pi.single (f w) (y w), ?_⟩
  rw [Matrix.mulVec_sum]
  funext i
  simp only [Finset.sum_apply, Matrix.mulVec_single]
  rw [Finset.sum_eq_single i]
  · simp [identity]
  · intro j _ neq
    have e : i ≠ j := Ne.symm neq
    simp [identity, e]
  · simp

#print axioms kernel_of_literal_pivots
#print axioms onto_of_literal_free

end RectangularH3.FBOriginalV24
