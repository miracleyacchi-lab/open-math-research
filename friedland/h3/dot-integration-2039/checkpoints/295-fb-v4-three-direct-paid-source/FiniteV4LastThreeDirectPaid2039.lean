import FiniteV4GeometryFromOrbit2039V5
import FinitePostDPGridPaidChecksOr2039

/- SOURCE ONLY. Actual conditional three V4 GridSpan endpoints are already
   certified. The literal high endpoint is identified via the accepted exact
   rankHighNumeric equation, not a fresh window or valid1160 cut. Each row
   enters the existing paid OR checker separately ONLY when its genuine
   original V4 orbit offer has been proved. All original seven row guards
   remain in ExactGridRowCover; no row is claimed paid by numeric data. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

/-- The existing paid checker API, at one literal exact guarded row. -/
def v4LiteralPaidRecord2039 {B : Scope} (key : RankRow2039)
    (proof : ExactGridRowCover2039 B key) : GridPaidSoundChecker2039 B :=
  ⟨fun x=>decide (key=x), fun x hit =>
    (show key=x from of_decide_eq_true hit) ▸ proof⟩

theorem v4LiteralRow125Cover2039 {B : Scope} (offer : V4OrbitOffer2039 25 25 125) :
    ExactGridRowCover2039 B ⟨25,25,452⟩ := by
  intro _guard
  change GridSpan 25 25 (smallRankHigh0225 25 25 452) 452
  have endpoint:smallRankHigh0225 25 25 452=125:=
    (rankHighNumeric_eq2039 25 25 452).symm.trans (by rfl)
  rw [endpoint]
  exact v4_grid_25_125_of_orbit2039 offer

theorem v4LiteralRow124Cover2039 {B : Scope} (offer : V4OrbitOffer2039 25 25 124) :
    ExactGridRowCover2039 B ⟨25,25,451⟩ := by
  intro _guard
  change GridSpan 25 25 (smallRankHigh0225 25 25 451) 451
  have endpoint:smallRankHigh0225 25 25 451=124:=
    (rankHighNumeric_eq2039 25 25 451).symm.trans (by rfl)
  rw [endpoint]
  exact v4_grid_25_124_of_orbit2039 offer

theorem v4LiteralRow154Cover2039 {B : Scope} (offer : V4OrbitOffer2039 27 27 154) :
    ExactGridRowCover2039 B ⟨27,27,545⟩ := by
  intro _guard
  change GridSpan 27 27 (smallRankHigh0225 27 27 545) 545
  have endpoint:smallRankHigh0225 27 27 545=154:=
    (rankHighNumeric_eq2039 27 27 545).symm.trans (by rfl)
  rw [endpoint]
  exact v4_grid_27_154_of_orbit2039 offer

/-- Independent physical FB offers can be consumed individually; no need
    to wait for the other two offers or prove an extra global cut. -/
def v4LiteralRow125Paid2039 (offer : V4OrbitOffer2039 25 25 125) :
    GridPaidSoundChecker2039 PostDPFB2039 :=
  v4LiteralPaidRecord2039 ⟨25,25,452⟩ (v4LiteralRow125Cover2039 offer)

def v4LiteralRow124Paid2039 (offer : V4OrbitOffer2039 25 25 124) :
    GridPaidSoundChecker2039 PostDPFB2039 :=
  v4LiteralPaidRecord2039 ⟨25,25,451⟩ (v4LiteralRow124Cover2039 offer)

def v4LiteralRow154Paid2039 (offer : V4OrbitOffer2039 27 27 154) :
    GridPaidSoundChecker2039 PostDPFB2039 :=
  v4LiteralPaidRecord2039 ⟨27,27,545⟩ (v4LiteralRow154Cover2039 offer)

#print axioms v4LiteralPaidRecord2039
#print axioms v4LiteralRow125Cover2039
#print axioms v4LiteralRow124Cover2039
#print axioms v4LiteralRow154Cover2039
#print axioms v4LiteralRow125Paid2039
#print axioms v4LiteralRow124Paid2039
#print axioms v4LiteralRow154Paid2039
end RectangularH3.DotFiniteNarrow2039
