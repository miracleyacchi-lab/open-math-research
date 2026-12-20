import BandLiteralConormal
import BandRawCoordinates
import Mathlib.Tactic.NormNum.Prime

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix

variable {K : Type*} [Field K] {a b c r : Nat}
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def pairMatrix (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) :
    Matrix (Fin r) (Fin a × Fin b) K :=
  fun t q => x t q.1 * y t q.2

/-- The actual radial-pair equations are read from every third-arm column
of the literal transposed tangent. Uses the row-major product (i,j). -/
theorem actual_pair_equations
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
    (u : TensorIndex a b c → K)
    (h : ((tangentMatrix x y z)ᵀ).mulVec u = 0) (k : Fin c) :
    (pairMatrix x y).mulVec (fun q => u (q.1,q.2,k)) = 0 := by
  funext t
  have hrow := congrFun h (t, .inr (.inr k))
  rw [literal_third_arm] at hrow
  simpa only [pairMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Pi.zero_apply] using hrow

theorem literal_second_arm
    (x : Fin r → Fin a → K) (y : Fin r → Fin b → K) (z : Fin r → Fin c → K)
    (u : TensorIndex a b c → K) (t : Fin r) (j : Fin b) :
    ((tangentMatrix x y z)ᵀ).mulVec u (t, .inr (.inl j)) =
      ∑ i : Fin a, ∑ k : Fin c, (x t i * z t k) * u (i,j,k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    tangentMatrix]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ q : Fin b, if j = q then
          (∑ k : Fin c, (x t i * z t k) * u (i,q,k)) else 0 := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : j = q <;> simp [hq]
    _ = _ := by simp

theorem EndpointInput.coordZ_on_front (e : EndpointInput) (hc : e.c ≤ e.r)
    (k i : Fin e.c) : e.coordZ (Fin.castLE hc k) i =
      if k.val = i.val then 1 else 0 := by
  simp [EndpointInput.coordZ, k.isLt]

/-- Feed the actual Unit-vector choice for the first c marks into both
literal arm equations. This stage is prior to choosing any nullspace basis. -/
theorem initial_literal_slice_equations
    (e : EndpointInput) (hc : e.c ≤ e.r)
    (u : TensorIndex e.a e.b e.c → ZMod 1009)
    (h : ((tangentMatrix e.coordX e.coordY e.coordZ)ᵀ).mulVec u = 0) (k : Fin e.c) :
    (∀ i : Fin e.a, (∑ j : Fin e.b, e.coordY (Fin.castLE hc k) j * u (i,j,k)) = 0) ∧
    (∀ j : Fin e.b, (∑ i : Fin e.a, e.coordX (Fin.castLE hc k) i * u (i,j,k)) = 0) := by
  classical
  let t : Fin e.r := Fin.castLE hc k
  have hreduce (q : ZMod 1009) (A : Fin e.c → ZMod 1009) :
      ∑ l : Fin e.c, (q * e.coordZ t l) * A l = q * A k := by
    rw [Finset.sum_eq_single k]
    · simp [t, EndpointInput.coordZ_on_front]
    · intro l _ hl
      have hn : k.val ≠ l.val := fun hval => hl (Fin.ext hval.symm)
      simp [t, EndpointInput.coordZ_on_front, hn]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  constructor
  · intro i
    have hi := congrFun h (t, .inl i)
    rw [literal_first_arm e.coordX e.coordY e.coordZ u t i] at hi
    simpa only [hreduce, Pi.zero_apply] using hi
  · intro j
    have hj := congrFun h (t, .inr (.inl j))
    rw [literal_second_arm e.coordX e.coordY e.coordZ u t j] at hj
    simpa only [hreduce, Pi.zero_apply] using hj

#print axioms actual_pair_equations
#print axioms initial_literal_slice_equations
end RectangularH3.LowDeficit.BAND
