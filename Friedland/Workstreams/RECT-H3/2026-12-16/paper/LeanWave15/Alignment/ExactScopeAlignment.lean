import Target
import ResearchVerification.Friedland.RectH3.PaperAssembly
import OfficialH3Extract

namespace FriedlandRectH3Alignment
open ResearchVerification.Friedland
abbrev UpstreamH3 := OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3

/-- Both mirrors preserve exactly the pinned upstream quantifiers and arithmetic. -/
theorem foundation_target_eq : RectH3.H3Exact = UpstreamH3 := rfl
theorem paper_target_eq : RectangularH3.H3Exact = UpstreamH3 := rfl

theorem foundation_grid_eq (a b c r : ℕ) :
    RectH3.BoundedWitness a b c r = RectangularH3.GridSpan a b c r := rfl

theorem foundation_complex_eq (a b c r : ℕ) :
    RectH3.ComplexWitness a b c r = RectangularH3.ComplexSpan a b c r := rfl

theorem paper_inputs_of_official (h : UpstreamH3) : RectangularH3.PaperInputs := by
  let hc : RectH3.H3Complex := (RectH3.exact_iff_complex.mp h)
  constructor
  all_goals
    intro a b c hs
    intros
    exact hc a b c hs.first hs.ordered₁ hs.ordered₂ hs.upper

theorem foundation_inputs_of_official (h : UpstreamH3) : RectH3.PaperAssembly.PaperInputs := by
  let hc : RectH3.H3Complex := (RectH3.exact_iff_complex.mp h)
  constructor
  all_goals
    intro a b c hs _
    exact hc a b c hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

theorem official_of_thirteen (h : RectangularH3.PaperInputs) : UpstreamH3 :=
  RectangularH3.official_of_paper_inputs h

theorem official_of_twenty (h : RectH3.PaperAssembly.PaperInputs) : UpstreamH3 :=
  RectH3.exact_iff_complex.mpr (RectH3.PaperAssembly.complex_from_paper h)

/-- Bundles are interchangeable for the final target; no inhabitant
of either bundle is produced by this equivalence. -/
theorem thirteen_iff_twenty :
    RectangularH3.PaperInputs ↔ RectH3.PaperAssembly.PaperInputs :=
  ⟨fun h => foundation_inputs_of_official (official_of_thirteen h),
   fun h => paper_inputs_of_official (official_of_twenty h)⟩

#print axioms foundation_target_eq
#print axioms paper_target_eq
#print axioms foundation_grid_eq
#print axioms foundation_complex_eq
#print axioms thirteen_iff_twenty
end FriedlandRectH3Alignment
