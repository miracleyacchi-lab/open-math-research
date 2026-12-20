import G29SharedCoordinateElimination

namespace RectangularH3.Packet
open Matrix
open scoped BigOperators Matrix

/-- In the actual pair chart, ordinary and shared products can have
components on owned arms. Only their projections must satisfy the
coordinate certificate. Restore the owner part with selected unit arms. -/
theorem surjective_of_arms_ordinary_shared {K P O H J : Type*} [CommRing K]
    [Fintype P] [Fintype O] [Fintype H] [Fintype J]
    [DecidableEq P] [DecidableEq O] [DecidableEq H] [DecidableEq J]
    (M : Matrix (P ⊕ (O ⊕ H)) J K) (arm : P → J) (ordinary : O → J) (shared : H → J)
    (hP : ∀ i p, M i (arm p) = if i = Sum.inl p then 1 else 0)
    (hO : ∀ i o, M (Sum.inr i) (ordinary o) = if i = Sum.inl o then 1 else 0)
    (hH : ∀ i h, M (Sum.inr (Sum.inr i)) (shared h) = if i = h then 1 else 0) :
    Function.Surjective M.mulVec := by
  classical
  intro f
  let Q : Matrix (O ⊕ H) J K := M.submatrix Sum.inr id
  obtain ⟨v,hv⟩ := surjective_of_coordinates_and_shared Q ordinary shared hO hH
    (fun q => f (Sum.inr q))
  let corr (p : P) := f (Sum.inl p) - (M.mulVec v) (Sum.inl p)
  refine ⟨v + ∑ p : P, Pi.single (arm p) (corr p), ?_⟩
  funext i
  change (M.mulVecLin (v + ∑ p : P, Pi.single (arm p) (corr p))) i = f i
  rw [map_add, map_sum]
  simp only [Pi.add_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single,
    Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul, hP]
  cases i with
  | inl p =>
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ p)]
    change (M.mulVec v (Sum.inl p)) + (f (Sum.inl p) - M.mulVec v (Sum.inl p)) = _
    rw [add_comm, sub_add_cancel]
  | inr q =>
    simp only [Sum.inr_ne_inl, if_false, zero_mul, Finset.sum_const_zero, add_zero]
    exact congrFun hv q

#print axioms surjective_of_arms_ordinary_shared
end RectangularH3.Packet
