import FBV4QR125GridPaidClosed2039

open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

def gridPaidCheckResidual2039 {B : Scope} (paid : GridPaidSoundChecker2039 B) : Scope :=
  fun a b r => B a b r ∧ paid.check ⟨a,b,r⟩=false

theorem box193_gridPaidCheckResidual_iff2039 {B : Scope}
    (paid : GridPaidSoundChecker2039 B) :
    Box193 B ↔ Box193 (gridPaidCheckResidual2039 paid) := by
  constructor
  · intro h a b r p
    exact h a b r p.1
  · intro h a b r p w q mixed one either any
    cases hit : paid.check (⟨a,b,r⟩ : RankRow2039) with
    | false => exact h a b r ⟨p,hit⟩ w q mixed one either any
    | true =>
        have covered := paid.sound (⟨a,b,r⟩ : RankRow2039) hit
        exact covered ⟨p,w,q,mixed,one,either,any⟩

/-- Optional list version uses already accepted OR soundness unchanged. -/
def gridPaidOrChecker2039 {B : Scope} (paid : List (GridPaidSoundChecker2039 B)) :
    GridPaidSoundChecker2039 B :=
  ⟨gridPaidChecksOr2039 paid,gridPaidChecksOr_sound2039 paid⟩

def PostDPFBMinusRow1252039 : Scope :=
  gridPaidCheckResidual2039 FBOriginalV24.v4_row125_paid_actual2039

theorem FB_postDP_row125_trim2039 :
    Box193 PostDPFB2039 ↔ Box193 PostDPFBMinusRow1252039 :=
  box193_gridPaidCheckResidual_iff2039 FBOriginalV24.v4_row125_paid_actual2039

theorem finite1275_postDP_row125_trim2039 :
    finite1275 ↔ Box193 PostDPFA2039 ∧ Box193 PostDPFBMinusRow1252039 :=
  trimFinite1275_BothDP29.trans (and_congr Iff.rfl FB_postDP_row125_trim2039)

#print axioms gridPaidCheckResidual2039
#print axioms box193_gridPaidCheckResidual_iff2039
#print axioms gridPaidOrChecker2039
#print axioms PostDPFBMinusRow1252039
#print axioms FB_postDP_row125_trim2039
#print axioms finite1275_postDP_row125_trim2039
end RectangularH3.DotFiniteNarrow2039
