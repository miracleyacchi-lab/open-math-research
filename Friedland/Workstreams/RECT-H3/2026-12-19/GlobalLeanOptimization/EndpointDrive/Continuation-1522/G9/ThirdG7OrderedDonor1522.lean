import ThirdG7DonorResidual1445

namespace RectangularH3.ThirdG9
open Matrix
variable {K I J P T : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P] [LT T]

abbrev EarlierChosen (sel : T → Prop) (j : T) := {i : T // i < j ∧ sel i}

/-- Entire ordered donor zero locus in the same original label roster,
expressed by earlier-centre annihilators and the diagonal of each mark.
Both directions of every selected star and no other cross are imposed. -/
theorem donor_ordered_incidence_readback
    (M : Matrix I J K) (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (sel : T → Prop)
    (U : T → I → K) (V : T → J → K) :
    (∀ j, dotProduct (U j) (M *ᵥ V j) = 0) ∧
      (∀ i j, i < j → sel i →
        dotProduct (U i) (M *ᵥ V j) = 0 ∧ dotProduct (U j) (M *ᵥ V i) = 0)
      ↔
    ∀ j,
      let X := Submodule.span K (Set.range fun i : EarlierChosen sel j =>
        donorFirstCoords M c (U i.val))
      let Y := Submodule.span K (Set.range fun i : EarlierChosen sel j =>
        donorDualCoords (donorSecondCoords M r c (V i.val)))
      donorFirstCoords M c (U j) ∈ Y.dualCoannihilator ∧
      donorDualCoords (donorSecondCoords M r c (V j)) ∈ X.dualAnnihilator ∧
      donorDualCoords (donorSecondCoords M r c (V j)) (donorFirstCoords M c (U j)) = 0 := by
  have hstep (j : T) :
      let X := Submodule.span K (Set.range fun i : EarlierChosen sel j =>
        donorFirstCoords M c (U i.val))
      let Y := Submodule.span K (Set.range fun i : EarlierChosen sel j =>
        donorDualCoords (donorSecondCoords M r c (V i.val)))
      (donorFirstCoords M c (U j) ∈ Y.dualCoannihilator ∧
        donorDualCoords (donorSecondCoords M r c (V j)) ∈ X.dualAnnihilator ∧
        donorDualCoords (donorSecondCoords M r c (V j)) (donorFirstCoords M c (U j)) = 0) ↔
      ((∀ i : EarlierChosen sel j, dotProduct (U j) (M *ᵥ V i.val) = 0) ∧
       (∀ i : EarlierChosen sel j, dotProduct (U i.val) (M *ᵥ V j) = 0) ∧
       dotProduct (U j) (M *ᵥ V j) = 0) := by
    dsimp only
    rw [donor_first_annihilator_read M r c hr hp
        (fun i : EarlierChosen sel j => V i.val) (U j),
      donor_second_annihilator_read M r c hr hp
        (fun i : EarlierChosen sel j => U i.val) (V j)]
    change ((_ ∧ _ ∧ dotProduct _ _ = 0) ↔ _)
    rw [← donor_coords_literal_eval M r c hr hp (U j) (V j)]
  constructor
  · rintro ⟨hd,hc⟩ j
    exact (hstep j).2 ⟨fun i => (hc i.val j i.property.1 i.property.2).2,
      fun i => (hc i.val j i.property.1 i.property.2).1, hd j⟩
  · intro h
    refine ⟨fun j => ((hstep j).1 (h j)).2.2, fun i j hij hi => ?_⟩
    have hh := (hstep j).1 (h j)
    exact ⟨hh.2.1 ⟨i,hij,hi⟩, hh.1 ⟨i,hij,hi⟩⟩

#print axioms donor_ordered_incidence_readback
end RectangularH3.ThirdG9
