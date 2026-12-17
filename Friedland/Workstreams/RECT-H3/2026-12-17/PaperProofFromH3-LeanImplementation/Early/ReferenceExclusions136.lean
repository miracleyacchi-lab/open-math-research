import EarlyFiveShort136
import UpstreamPencil136

/-! The four exact official exclusions from the pinned reduction itself.
Using the inherited Pencil and FiveSlice demonstrations, no witness
for these four leaves is supplied as an extra premise. -/
namespace RectangularH3.Backwards107

theorem goal_of_child_or_official_exclusion136 {a b c : ℕ}
    (hs : Strict a b c) (rest : child a b c → Goal a b c) : Goal a b c := by
  by_cases hA : a = 4 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := hA
    exact HigherSlicePencilEngine.four_superdiagonal hs.ordered₁
  have hneA : (a, c) ≠ (4, b + 1) := fun h => hA ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  by_cases h5 : a = 5 ∧ c = b + 1
  · obtain ⟨rfl, rfl⟩ := h5
    exact short_five_plus_one136 hs.ordered₁
  have hne5 : (a, c) ≠ (5, b + 1) := fun h => h5 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  by_cases hB : ∃ k : ℕ, (a, b, c) = (4, 2 * k, 2 * k + 2)
  · obtain ⟨k, hk⟩ := hB
    have ha4 : a = 4 := congrArg Prod.fst hk
    have hb2 : b = 2 * k := congrArg (fun t => t.2.1) hk
    have hc2 : c = 2 * k + 2 := congrArg (fun t => t.2.2) hk
    subst ha4; subst hb2; subst hc2
    have hab := hs.ordered₁
    exact HigherSlicePencilEngine.four_even_step_two (by omega)
  have hneB : ∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2) := fun k hk => hB ⟨k, hk⟩
  by_cases hC : ∃ k : ℕ, (a, b, c) = (6, 2 * k, 2 * k + 4)
  · obtain ⟨k, hk⟩ := hC
    have ha6 : a = 6 := congrArg Prod.fst hk
    have hb2 : b = 2 * k := congrArg (fun t => t.2.1) hk
    have hc2 : c = 2 * k + 4 := congrArg (fun t => t.2.2) hk
    subst ha6; subst hb2; subst hc2
    have hab := hs.ordered₁
    exact HigherSlicePencilEngine.six_even_step_four (by omega)
  have hneC : ∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4) := fun k hk => hC ⟨k, hk⟩
  exact rest ⟨hneA,hne5,hneB,hneC⟩

/-- Full official rectangular H3 is equivalent to its four-exclusion child,
without assuming the four already-proved infinite families. -/
theorem reference_h3_iff_child136 : Reference.H3 ↔ Reference.H2 := by
  constructor
  · intro h a b c ha hb hc hu _ _ _ _
    exact h a b c ha hb hc hu
  · intro h a b c ha hb hc hu
    exact goal_of_child_or_official_exclusion136 ⟨ha,hb,hc,hu⟩
      (fun ⟨hA,h5,hB,hC⟩ => h a b c ha hb hc hu hA h5 hB hC)

/-- Keeps the three fixed middle-grid obligations explicit, and asks the
remaining PaperRows *only* on the genuine official child. -/
theorem literal_h3_iff_paperRows_child136 (m : Middle) : Reference.H3 ↔ PaperRows child :=
  reference_h3_iff_child136.trans (literal_child_iff_paperRows m)

#print axioms goal_of_child_or_official_exclusion136
#print axioms reference_h3_iff_child136
#print axioms literal_h3_iff_paperRows_child136
end RectangularH3.Backwards107
