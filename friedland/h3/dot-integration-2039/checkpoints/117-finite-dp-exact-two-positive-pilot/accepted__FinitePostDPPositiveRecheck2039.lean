import FinitePostDPPurePositiveRecheck2039
import FinitePostDPExecutableBridge2039

/-! SOURCE-ONLY positive literal rechecks through the ACCEPTED exact
    executable equality. No inference that either point was a true pre-DP
    residual, or that any other row is covered. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

theorem sampleFA_actualFast2039 : RectangularH3.V24Central.DP29.fast 13 16 46 4 43556142968416352979093020494679636967428=true := by
  rw [←dpFastNumeric_eq2039]
  exact sampleFA_pureFast2039

theorem sampleFA_actualHigh2039 : smallRankHigh0225 13 16 132=46 := by
  rw [←rankHighNumeric_eq2039]
  exact sampleFA_pureHigh2039

theorem sampleFA_actualPaid2039 : paidFB_DP29 13 16 46 :=
  ⟨by decide,4,43556142968416352979093020494679636967428,by decide,by decide,sampleFA_actualFast2039⟩

theorem sampleFA_actualGrid2039 : GridSpan 13 16 46 (expected 13 16 46) :=
  RectangularH3.V24Central.DP29.fastGrid sampleFA_actualFast2039

/-- This point cannot be a true POST-DP row, irrespective of older guards. -/
theorem sampleFA_excludedPostDP2039 : ¬PostDPFA2039 13 16 132 := by
  intro p
  apply p.2
  rw [sampleFA_actualHigh2039]
  exact sampleFA_actualPaid2039

#print axioms sampleFA_actualFast2039
#print axioms sampleFA_actualHigh2039
#print axioms sampleFA_actualPaid2039
#print axioms sampleFA_actualGrid2039
#print axioms sampleFA_excludedPostDP2039

theorem sampleFB_actualFast2039 : RectangularH3.V24Central.DP29.fast 25 25 88 3 563415478448696147305363740092868241392947682240423840601207363276345852360187904=true := by
  rw [←dpFastNumeric_eq2039]
  exact sampleFB_pureFast2039

theorem sampleFB_actualHigh2039 : smallRankHigh0225 25 25 405=88 := by
  rw [←rankHighNumeric_eq2039]
  exact sampleFB_pureHigh2039

theorem sampleFB_actualPaid2039 : paidFB_DP29 25 25 88 :=
  ⟨by decide,3,563415478448696147305363740092868241392947682240423840601207363276345852360187904,by decide,by decide,sampleFB_actualFast2039⟩

theorem sampleFB_actualGrid2039 : GridSpan 25 25 88 (expected 25 25 88) :=
  RectangularH3.V24Central.DP29.fastGrid sampleFB_actualFast2039

/-- This point cannot be a true POST-DP row, irrespective of older guards. -/
theorem sampleFB_excludedPostDP2039 : ¬PostDPFB2039 25 25 405 := by
  intro p
  apply p.2
  rw [sampleFB_actualHigh2039]
  exact sampleFB_actualPaid2039

#print axioms sampleFB_actualFast2039
#print axioms sampleFB_actualHigh2039
#print axioms sampleFB_actualPaid2039
#print axioms sampleFB_actualGrid2039
#print axioms sampleFB_excludedPostDP2039

end RectangularH3.DotFiniteNarrow2039
