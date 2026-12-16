import FortyEightTeams
import Wave15AxisRoutes

/-!
Combine the already checked short, near and long routes with the new
unclipped, plateau-top-only thick interface. The small and large boundary
conventions remain distinct. No monotonicity of a filter is assumed.
-/
namespace RectangularH3.FortyEight
open SubmissionWave14 SubmissionWave15

def Live (a b c : ℕ) : Prop :=
  ¬ SlicedZero a b c ∧ ¬ SpareCovered a b c ∧ ¬ AxisCovered a b c

theorem live_outside : CoveredOutside Live := by
  intro a b c e h
  by_cases hz : SlicedZero a b c
  · exact complex_of_grid (grid_sliced_zero hz)
  by_cases hs : SpareCovered a b c
  · exact complex_of_grid (Packet.Multi.Spare.grid_slice e.strict hs)
  by_cases ha : AxisCovered a b c
  · exact complex_of_grid (grid_axis_covered e.strict ha)
  exact (h ⟨hz,hs,ha⟩).elim

structure CurrentCommon : Prop where
  short39 : ShortSeed39
  short70 : ShortSeed70
  shortEight : ShortEightAfterThree
  shortAbove : SubmissionWave10.ShortSeedsAbove 8
  near : ∀ a b c, Strict a b c → Residual a b c → L a b<c → c≤L a b+4 →
    ¬ FourFirstGap a b c → ¬ SpareCovered a b c → ¬ AxisCovered a b c →
    GridSpan a b c (expected a b c)
  thin : ∀ a b c, Strict a b c → Residual a b c → L a b+5≤c →
    ¬ SpareCovered a b c → ¬ AxisCovered a b c → deficit a b c ≤ 3*b →
    GridSpan a b c (expected a b c)

/-- The thick arm asks only about endpoints with the current checked gates
excluded there; every lower point is recovered by genuine span projection. -/
theorem exact_iff_current_teams : H3Exact ↔ CurrentCommon ∧ Teams Live := by
  constructor
  · intro h
    have H := exact_iff_after_axis.mp h
    exact ⟨⟨H.short39,H.short70,H.shortEight,H.shortAbove,H.near,
      fun a b c hs hr hc hS hA _ => H.long a b c hs hr hc hS hA⟩,teams_of_exact h Live⟩
  · rintro ⟨base,h⟩
    apply exact_iff_after_axis.mpr
    refine ⟨base.short39,base.short70,base.shortEight,base.shortAbove,base.near,?_⟩
    intro a b c hs hr hc hS hA
    by_cases he : deficit a b c ≤ 3*b
    · exact base.thin a b c hs hr hc hS hA he
    exact thick_grid live_outside h hs hc (by omega)

/-- Conditional on the four endpoint teams and the common residual, this
constructs each of the original 13, including every overlap. -/
theorem paper_of_current_teams (base : CurrentCommon) (h : Teams Live) : PaperInputs := by
  have H := exact_iff_grid.mp (exact_iff_current_teams.mpr ⟨base,h⟩)
  exact paper_of_spans (fun hs => complex_of_grid (H _ _ _ hs))

#print axioms live_outside
#print axioms exact_iff_current_teams
#print axioms paper_of_current_teams
#print axioms Boundary.boundary_grid
#print axioms Boundary.inclusive_of_exact
end RectangularH3.FortyEight
