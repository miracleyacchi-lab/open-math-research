import ThirdG7ActualDiagonal1331

namespace RectangularH3.ThirdG9
variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I]

/-- Selected-centre strata in literal processing order: each coordinate type
records only the new free residual slots, excluding already-chosen lifts. -/
inductive G7StepChart (I : Type*)
  | none
  | left
  | right
  | paired (i : I)

def G7StepChart.Slots : G7StepChart I → Type _
  | .none => {_j : I // False}
  | .left | .right => I
  | .paired i => I ⊕ {j // j ≠ i}

noncomputable def g7StepPair (F : (I → K) →ₗ[K] (I → K) →ₗ[K] K) :
    (c : G7StepChart I) → (c.Slots → K) → (I → K) × (I → K)
  | .none, _ => (0,0)
  | .left, z => (z,0)
  | .right, z => (0,z)
  | .paired i, z =>
    (fun b => z (.inl b), g7OnePivot (g7LinearCoeffs (F (fun b => z (.inl b)))) i
      (fun j => z (.inr j)))

def G7StepChart.leftRaised : G7StepChart I → Bool
  | .left | .paired _ => true
  | _ => false

def G7StepChart.rightRaised : G7StepChart I → Bool
  | .right | .paired _ => true
  | _ => false

/-- Covers every actual residual diagonal, retaining the same residual vectors
and rank increments. The projected pivot coefficient is the literal one. -/
theorem g7_actual_step_chart_cover
    (F : (I → K) →ₗ[K] (I → K) →ₗ[K] K) (hF : Function.Injective F)
    (x y : I → K) (hxy : F x y = 0) :
    ∃ c : G7StepChart I, ∃ z : c.Slots → K,
      g7StepPair F c z = (x,y) ∧
      (c.leftRaised = true ↔ x ≠ 0) ∧ (c.rightRaised = true ↔ y ≠ 0) ∧
      (∀ i, c = .paired i → g7LinearCoeffs (F x) i ≠ 0) := by
  classical
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · subst x
    subst y
    exact ⟨.none, (fun j => j.property.elim), rfl, by simp [G7StepChart.leftRaised],
      by simp [G7StepChart.rightRaised], by intro i h; cases h⟩
  · subst x
    exact ⟨.right, y, rfl, by simp [G7StepChart.leftRaised],
      by simp [G7StepChart.rightRaised,hy], by intro i h; cases h⟩
  · subst y
    exact ⟨.left, x, rfl, by simp [G7StepChart.leftRaised,hx],
      by simp [G7StepChart.rightRaised], by intro i h; cases h⟩
  · have hf : F x ≠ 0 := fun h => hx (hF (h.trans (map_zero F).symm))
    obtain ⟨i,hi⟩ := g7_actual_nonradical_has_pivot (F x) hf
    refine ⟨.paired i, Sum.elim x (fun j => y j.val), ?_, ?_, ?_, ?_⟩
    · apply Prod.ext
      · rfl
      · change g7OnePivot (g7LinearCoeffs (F x)) i (fun j => y j.val) = y
        apply g7_onePivot_readback _ _ _ hi
        rw [← g7_diagonal_in_actual_frame]
        exact hxy
    · simp [G7StepChart.leftRaised,hx]
    · simp [G7StepChart.rightRaised,hy]
    · intro j hij
      cases hij
      exact hi


/-- Free lift coordinates are retained in all four residual strata. -/
theorem g7_step_chart_total_slots (P Q : Type*) [Fintype P] [Fintype Q]
    (c : G7StepChart I) [Fintype c.Slots] :
    Fintype.card (P ⊕ Q ⊕ c.Slots) =
      Fintype.card P + Fintype.card Q + (match c with
      | .none => 0
      | .left | .right => Fintype.card I
      | .paired _ => 2 * Fintype.card I - 1) := by
  have hs : Fintype.card c.Slots = (match c with
      | .none => 0
      | .left | .right => Fintype.card I
      | .paired _ => 2 * Fintype.card I - 1) := by
    cases c with
    | none => exact Fintype.card_eq_zero_iff.mpr ⟨fun j => j.property⟩
    | left => exact Fintype.card_congr' (show (G7StepChart.left : G7StepChart I).Slots = I from rfl)
    | right => exact Fintype.card_congr' (show (G7StepChart.right : G7StepChart I).Slots = I from rfl)
    | paired i =>
        calc
          _ = Fintype.card (I ⊕ {j // j ≠ i}) :=
            Fintype.card_congr' (show (G7StepChart.paired i).Slots = (I ⊕ {j // j ≠ i}) from rfl)
          _ = _ := g7_effective_nonzero_pair_slots i
  rw [Fintype.card_sum, Fintype.card_sum, hs, Nat.add_assoc]

#print axioms g7_actual_step_chart_cover
#print axioms g7_step_chart_total_slots
end RectangularH3.ThirdG9
