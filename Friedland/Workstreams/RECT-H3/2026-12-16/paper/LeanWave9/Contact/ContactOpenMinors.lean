import ContactMinorSections
import Mathlib.Algebra.Polynomial.Roots

namespace RectangularH3.Contact
open Polynomial
variable {K H I J : Type*} [Field K] [Infinite K] [Fintype H] [DecidableEq H]

/-- Vanishing checked throughout the nonzero-pivot chart implies the
required polynomial identity, even at the excluded specializations. -/
theorem open_bordered_polynomials_zero
    (A : Matrix H H K[X]) (B : Matrix H J K[X])
    (C : Matrix I H K[X]) (E : Matrix I J K[X])
    (t : K) (hd : A.det.eval t ≠ 0)
    (h : ∀ z, A.det.eval z ≠ 0 → ∀ i j,
      (evalMatrix z (Matrix.fromBlocks A
        (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
        (fun (_ : Unit) (_ : Unit) => E i j))).det = 0) :
    ∀ i j, (Matrix.fromBlocks A
        (fun k (_ : Unit) => B k j) (fun (_ : Unit) k => C i k)
        (fun (_ : Unit) (_ : Unit) => E i j)).det = 0 := by
  intro i j
  let M : Matrix (H ⊕ Unit) (H ⊕ Unit) K[X] := Matrix.fromBlocks A
    (fun k _ => B k j) (fun _ k => C i k) (fun _ _ => E i j)
  have ha : A.det ≠ 0 := by
    intro he
    exact hd (by rw [he,eval_zero])
  have hp : A.det * M.det = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro z
    rw [eval_mul]
    by_cases hz : A.det.eval z = 0
    · rw [hz,zero_mul]
    · have hb : M.det.eval z = 0 := by
        calc
          M.det.eval z = (evalMatrix z M).det := (Polynomial.evalRingHom z).map_det M
          _ = 0 := h z hz i j
      rw [hb,mul_zero]
  exact (mul_eq_zero.mp hp).resolve_left ha

#print axioms open_bordered_polynomials_zero
end RectangularH3.Contact
