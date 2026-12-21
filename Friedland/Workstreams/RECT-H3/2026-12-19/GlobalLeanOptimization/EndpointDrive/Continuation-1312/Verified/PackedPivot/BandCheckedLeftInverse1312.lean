import BandSelectedPivotBridge1200

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators

variable {K I C P F : Type*} [Field K] [Fintype C] [Fintype P]
  [Fintype F] [DecidableEq P] [DecidableEq F]

/-- The two product receipts have the actual forward direction as a consequence.
A numeric pivot is used only through its proven equality to the selected
physical pivot.  The selected rows need not contain every physical equation. -/
theorem kernel_reconstruct_of_checked_left_inverse1312
    (A : Matrix I C K) (N : Matrix C F K)
    (e : P ⊕ F ≃ C) (s : P → I)
    (Q L : Matrix P P K)
    (hPhys : A.submatrix s (fun j => e (.inl j)) = Q)
    (hInverse : L * Q = 1)
    (hfree : N.submatrix (fun f => e (.inr f)) id = 1)
    (hRel : Q * N.submatrix (fun j => e (.inl j)) id =
      -A.submatrix s (fun j => e (.inr j)))
    (x : C → K) (hx : A.mulVec x = 0) :
    N.mulVec (fun f => x (e (.inr f))) = x := by
  apply kernel_reconstruct_of_selected_injective1200 A N e s hfree _ _ x hx
  · ext i j
    change (∑ c : C, A (s i) c * N c j) = 0
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hl : (∑ k : P, A (s i) (e (.inl k)) * N (e (.inl k)) j) =
        -A (s i) (e (.inr j)) := by
      have h := congrFun (congrFun hRel i) j
      rw [← hPhys] at h
      exact h
    have hf (k : F) : N (e (.inr k)) j = (1 : Matrix F F K) k j :=
      congrFun (congrFun hfree k) j
    rw [hl]
    simp [hf, Matrix.one_apply]
  · rw [hPhys]
    intro y z h
    have h' := congrArg L.mulVec h
    simpa only [Matrix.mulVec_mulVec, hInverse, Matrix.one_mulVec] using h'

#print axioms kernel_reconstruct_of_checked_left_inverse1312
end RectangularH3.LowDeficit.BAND
