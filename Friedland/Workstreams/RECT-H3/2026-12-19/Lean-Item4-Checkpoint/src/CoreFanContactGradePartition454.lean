import CoreFanContactOmission453

namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap
noncomputable section

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Splitting the surviving labels into the selected prefix and
the remaining outside labels preserves their exact total span. -/
theorem contact_prefix_outside_partition454 (D : I → Submodule K V)
    (P : Set I) (i : I) (hi : i∉P) :
    (⨆ j : P, D j.val) ⊔ (⨆ j : {j : I // j∉P ∧ j≠i}, D j.val) =
      omittedContact453 D i := by
  classical
  apply le_antisymm
  · apply sup_le
    · apply iSup_le
      intro j
      have hj : j.val≠i := fun h => hi (h ▸ j.property)
      exact le_iSup (fun k : {k : I // k≠i} => D k.val) ⟨j.val,hj⟩
    · apply iSup_le
      intro j
      exact le_iSup (fun k : {k : I // k≠i} => D k.val) ⟨j.val,j.property.2⟩
  · apply iSup_le
    intro j
    by_cases hj : j.val∈P
    · exact (le_iSup (fun k : P => D k.val) ⟨j.val,hj⟩).trans le_sup_left
    · exact (le_iSup (fun k : {k : I // k∉P ∧ k≠i} => D k.val)
        ⟨j.val,hj,j.property⟩).trans le_sup_right

#print axioms contact_prefix_outside_partition454
end
end RectangularH3.FortyEight.SmallWide
