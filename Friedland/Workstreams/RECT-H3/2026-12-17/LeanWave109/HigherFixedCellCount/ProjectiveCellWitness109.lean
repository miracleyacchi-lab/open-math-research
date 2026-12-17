import ProjectiveTangentRecord108
/-! Each retained cell of the genuine marked record contributes one
block of annihilator constraints. A shared cell need not be cloned. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
set_option linter.unusedSectionVars false

variable {K H L C W : Type*} [Field K] [Fintype H] [Fintype L] [Fintype C] [Fintype W]

/-- The row owner for a marked row; otherwise the selected column owner. -/
def primaryOwner : RecordDomain H L C → H :=
  Sum.elim Prod.fst Prod.snd

theorem primary_owner_actual_slot (es : H ↪ C) (t : RecordDomain H L C) :
    ∃ d, pairSlots es (primaryOwner t) d = t := by
  rcases t with ⟨h,c⟩ | ⟨l,h⟩
  · exact ⟨.inr c,rfl⟩
  · exact ⟨.inl (.inr l),rfl⟩

/-- A retained cell gives an actual vector in its primary pair's
tangent readout, not a second independently assigned record coordinate. -/
theorem primary_cell_in_readout [DecidableEq H] [DecidableEq L] [DecidableEq C]
    (es : H ↪ C) (z : W × Retained (radialMarks (L:=L) es) → K)
    (t : Retained (radialMarks (L:=L) es)) :
    (fun w => z (w,t)) ∈ Set.range (restoredPair es z (primaryOwner t.val)).mulVec := by
  classical
  obtain ⟨d,hd⟩ := primary_owner_actual_slot es t.val
  refine ⟨Pi.single d 1,?_⟩
  rw [Matrix.mulVec_single_one]
  funext w
  have hh : t.val ∉ Set.range (radialMarks (L:=L) es) := t.property
  change radialRestored es z w (pairSlots es (primaryOwner t.val) d) = z (w,t)
  rw [hd]
  simp only [radialRestored,Matrix.of_apply,dif_neg hh]
  exact congrArg (fun c : Retained (radialMarks (L:=L) es) => z (w,c)) (Subtype.ext rfl)

/-- If every projected tangent is annihilated by its labelwise tests,
then for each physical cell we may retain at least its primary block
of tests. This implication discards constraints, not shared cells. -/
theorem incidence_retains_primary_cells [DecidableEq H] [DecidableEq L] [DecidableEq C]
    {U : Type*} [AddCommMonoid U] [Module K U]
    (es : H ↪ C) (z : W × Retained (radialMarks (L:=L) es) → K)
    (q : H → (W → K) →ₗ[K] U)
    (hz : ∀ h, ∀ v ∈ Set.range (restoredPair es z h).mulVec, q h v = 0)
    (t : Retained (radialMarks (L:=L) es)) :
    q (primaryOwner t.val) (fun w => z (w,t)) = 0 :=
  hz _ _ (primary_cell_in_readout es z t)

theorem retained_cell_count (es : H ↪ C) :
    Fintype.card (Retained (radialMarks (L:=L) es)) =
      Fintype.card H * (Fintype.card C + Fintype.card L - 1) := by
  classical
  rw [retained_card]
  simp only [RecordDomain,Fintype.card_sum,Fintype.card_prod]
  rw [Nat.mul_comm (Fintype.card L),← Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_one]

#print axioms primary_cell_in_readout
#print axioms incidence_retains_primary_cells
#print axioms retained_cell_count
end
end RectangularH3.Projective
