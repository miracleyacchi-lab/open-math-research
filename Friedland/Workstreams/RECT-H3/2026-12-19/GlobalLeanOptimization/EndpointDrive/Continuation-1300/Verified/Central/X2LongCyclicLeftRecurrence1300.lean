import X2LongCyclicTail1237

namespace RectangularH3.X2
open Matrix Polynomial
variable {k : Type*} [Field k] {m : ℕ}

/-- Literal left-kernel equation on the original cyclic columns of §6.12.
This is the recurrence whose closure becomes the root constraint on a
permutation orbit; it does not assume the root constraint itself. -/
theorem long_cyclic_left_recurrence1300 (e : Equiv.Perm (Fin m))
    (w : Fin m → k) (d : Fin m → ℕ) (t : k) (z : Fin m → k) :
    z ᵥ* (longIdealMatrix1237 (longCyclicShift1237 e w) d).map (eval t) = 0 ↔
      ∀ j, z j + w j * t ^ d j * z (e j) = 0 := by
  classical
  let T : Matrix (Fin m) (Fin m) k :=
    Matrix.of (fun i j => if e j = i then w j * t ^ d j else 0)
  have ht : (longIdealMatrix1237 (longCyclicShift1237 e w) d).map (eval t) =
      1 + T := by
    ext i j
    by_cases h : e j = i <;> by_cases hij : i = j <;>
      simp [longIdealMatrix1237,longCyclicShift1237,T,h,hij]
  have hT (j : Fin m) : (z ᵥ* T) j = w j * t ^ d j * z (e j) := by
    rw [Matrix.vecMul,dotProduct]
    trans z (e j) * (if e j = e j then w j * t ^ d j else 0)
    · exact Finset.sum_eq_single (e j) (by
        intro i _ hi
        simp [T,ne_comm.mp hi]) (by simp)
    · simp [mul_comm]
  rw [ht, Matrix.vecMul_add, Matrix.vecMul_one]
  constructor
  · intro h j
    have hj := congrFun h j
    simpa only [Pi.add_apply, Pi.zero_apply, hT] using hj
  · intro h
    funext j
    simpa only [Pi.add_apply, Pi.zero_apply, hT] using h j

#print axioms long_cyclic_left_recurrence1300
end RectangularH3.X2
