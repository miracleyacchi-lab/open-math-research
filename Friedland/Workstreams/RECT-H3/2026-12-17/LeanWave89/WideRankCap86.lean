import WideLabels80

/-! Select the largest old rank rather than assuming the count bound
has a sharp witness. The witness is only for this one owner's old family. -/
namespace RectangularH3.FortyEight.Wide67
open Module
noncomputable section
variable {a b r : ℕ} {η I : Type} [Fintype I]

theorem attainedOld86 {σ : Type} (A : PairPolys a b I σ) :
    ∃ z : σ → ℂ, ∀ w, finrank ℂ (oldSpace A w) ≤ finrank ℂ (oldSpace A z) := by
  let f := fun z : σ → ℂ => finrank ℂ (oldSpace A z)
  have hb : BddAbove (Set.range f) := by
    refine ⟨Fintype.card I,?_⟩
    rintro _ ⟨z,rfl⟩
    exact finrank_range_le_card (R := ℂ) (oldColumns A z)
  obtain ⟨z,hz⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  refine ⟨z,fun w => ?_⟩
  change f w ≤ f z
  rw [hz]
  exact le_csSup hb (Set.mem_range_self w)

/-- No exact paper dimension equality is needed to use radial
supplementation: the pointwise upper capacity suffices. -/
def attainedFixedSchedule86 (C O : Finset (Fin r))
    (A : PairPolys a b I (PriorCoordinates a b O η))
    (cap : ∀ z, finrank ℂ (oldSpace A z) + (C \ O).card ≤ a*b) :
    ActualSchedule a b r η :=
  let z := Classical.choose (attainedOld86 A)
  scheduleOfFixed C O (finrank ℂ (oldSpace A z)) A
    (Classical.choose_spec (attainedOld86 A)) ⟨z,rfl⟩ (cap z)

theorem actualLabel86 (C O : Finset (Fin r))
    (A : PairPolys a b I (PriorCoordinates a b O η))
    (cap : ∀ z, finrank ℂ (oldSpace A z) + (C \ O).card ≤ a*b)
    (j : Fin (C \ O).card) :
    (attainedFixedSchedule86 C O A cap).labels j ∈ C ∧
      (attainedFixedSchedule86 C O A cap).labels j ∉ O :=
  fixedRemainder_mem C O j

#print axioms attainedOld86
#print axioms actualLabel86
end
end RectangularH3.FortyEight.Wide67
