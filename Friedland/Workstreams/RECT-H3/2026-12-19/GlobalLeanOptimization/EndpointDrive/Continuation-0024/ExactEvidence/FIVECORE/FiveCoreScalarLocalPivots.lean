import FiveCorePhysicalCommonGeneric

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix MvPolynomial RectangularH3.Contact

variable {I J H : Type*} [Fintype I] [Fintype H] [DecidableEq H]

/-- One variable per unmarked scalar cell and target coordinate. A crossed
cell is indexed once, not separately for each selected tangent domain. -/
noncomputable def markedScalarEntries (M : J → Prop) [DecidablePred M] :
    Matrix H J (MvPolynomial (H × {j // ¬ M j}) ℂ) :=
  fun h j => if e : ¬ M j then X (h,⟨j,e⟩) else 0

/-- The local scalar onto hypotheses in the normalization follow on a
single nonempty polynomial open. The slots are local, but the evaluated
scalar matrix is shared, including the literal crossed cells. -/
theorem common_marked_scalar_local_pivots (M : J → Prop) [DecidablePred M]
    (pivot : I → H ↪ {j // ¬ M j}) :
    Generic (fun z : H × {j // ¬ M j} → ℂ =>
      (∀ i : I, eval z ((markedScalarEntries M).submatrix id
        (fun j => (pivot i j).val)).det ≠ 0) ∧
      ∀ (h : H) (j : J), M j → eval z (markedScalarEntries M h j) = 0) := by
  classical
  have hp (i : I) :
      Generic (fun z : H × {j // ¬ M j} → ℂ =>
        eval z ((markedScalarEntries M).submatrix id (fun j => (pivot i j).val)).det ≠ 0) := by
    let Q : Matrix H H (MvPolynomial (H × {j // ¬ M j}) ℂ) :=
      (markedScalarEntries M).submatrix id (fun j => (pivot i j).val)
    let z : H × {j // ¬ M j} → ℂ := fun p => if pivot i p.1 = p.2 then 1 else 0
    have hQ : Q.map (eval z) = 1 := by
      ext h j
      have hh : ¬ M (pivot i j).val := (pivot i j).property
      change eval z (if e : ¬ M (pivot i j).val then X (h,⟨_,e⟩) else 0) = _
      simp [hh,z,Matrix.one_apply,(pivot i).injective.eq_iff,eq_comm]
    have hne : Q.det ≠ 0 := by
      intro hz
      have h : (eval z) Q.det = 1 := by rw [(eval z).map_det,RingHom.mapMatrix_apply,hQ,Matrix.det_one]
      rw [hz,map_zero] at h
      exact zero_ne_one h
    exact ⟨Q.det,hne,fun z hz => hz⟩
  apply (generic_forall hp).mono
  intro z hz
  refine ⟨hz,?_⟩
  intro h j hj
  simp [markedScalarEntries,hj]

#print axioms common_marked_scalar_local_pivots
end RectangularH3.FiveCorePoles.Cotangent
