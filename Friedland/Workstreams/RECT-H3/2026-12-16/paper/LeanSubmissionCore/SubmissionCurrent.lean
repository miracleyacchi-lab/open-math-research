import SubmissionScope
import B9Scope7
import B9Band8_10_20

/-! The current smallest obligation, partitioned only where the proof
strategies differ. Each route receives a residual, not the full problem. -/
namespace RectangularH3.Submission

def NewFinite (a b c : ℕ) : Prop :=
  b=9 ∧ (a=7 ∨ (a=8 ∧ 10≤c ∧ c≤20))

structure CurrentResidual (a b c : ℕ) : Prop extends Residual a b c where
  outsideNewFinite : ¬ NewFinite a b c

abbrev CurrentRemaining : Prop :=
  ∀ a b c, Strict a b c → CurrentResidual a b c → GridSpan a b c (expected a b c)

theorem exact_iff_current : H3Exact ↔ CurrentRemaining := by
  constructor
  · exact fun h a b c hs _ => exact_iff_grid.mp h a b c hs
  · intro h
    apply exact_iff_remaining.mpr
    intro a b c hs hr
    by_cases hb : NewFinite a b c
    · obtain ⟨rfl,ha|⟨ha,hl,hu⟩⟩ := hb
      · subst a
        exact Binary.all_grid_7_9 hs
      · subst a
        exact Binary.grid_band_8_9_10_20 hs hl hu
    · exact h a b c hs ⟨hr,hb⟩

/-- For the remaining formats only: the three route interfaces are disjoint.
Already checked widths and easy cases do not occur in any of the inputs. -/
structure RequiredRoutes : Prop where
  shortAxis : ∀ a b c, Strict a b c → CurrentResidual a b c → c<L a b →
    GridSpan a b c (expected a b c)
  nearAbove : ∀ a b c, Strict a b c → CurrentResidual a b c →
    L a b<c → c≤L a b+4 → GridSpan a b c (expected a b c)
  longAxis : ∀ a b c, Strict a b c → CurrentResidual a b c → L a b+5≤c →
    GridSpan a b c (expected a b c)

theorem exact_iff_routes : H3Exact ↔ RequiredRoutes := by
  constructor
  · intro he
    have H := exact_iff_current.mp he
    exact ⟨fun a b c h hr _ => H a b c h hr,
      fun a b c h hr _ _ => H a b c h hr, fun a b c h hr _ => H a b c h hr⟩
  · intro h
    apply exact_iff_current.mpr
    intro a b c hs hr
    by_cases hl : c<L a b
    · exact h.shortAxis a b c hs hr hl
    by_cases hc : c≤L a b+4
    · exact h.nearAbove a b c hs hr (by have := hr.toResidual.notDiagonal; omega) hc
    · exact h.longAxis a b c hs hr (by omega)

theorem inclusive_of_routes (h : RequiredRoutes) {a b c : ℕ} (hi : Inclusive a b c) :
    GridSpan a b c (expected a b c) :=
  Boundary.inclusive_of_exact (exact_iff_routes.mpr h) hi

#print axioms exact_iff_current
#print axioms exact_iff_routes
#print axioms inclusive_of_routes
end RectangularH3.Submission
