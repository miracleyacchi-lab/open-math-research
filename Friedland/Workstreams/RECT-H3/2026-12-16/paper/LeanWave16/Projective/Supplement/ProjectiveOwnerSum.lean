import ProjectiveGauge

namespace RectangularH3.Projective
noncomputable section

/-- Contract the actual owner basis column with its matching second
coordinate. Dependent owner counts and zero-count columns are allowed. -/
theorem owner_slice_sum {J K : Type*} [Fintype J] [DecidableEq J] [Semiring K]
    {Own : J → Type*} [∀ j,Fintype (Own j)]
    (j : J) (x v : ∀ i, Own i → K) :
    (∑ p : Σ i,Own i, (if j=p.1 then x p.1 p.2 else 0)*v p.1 p.2) =
      ∑ o : Own j, x j o*v j o := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, if j=i then ∑ o : Own i, x i o*v i o else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : j=i <;> simp [h]
    _ = _ := Fintype.sum_ite_eq _ _

#print axioms owner_slice_sum
end
end RectangularH3.Projective
