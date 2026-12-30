import FinitePostDPDirectGridShards2039

/-! SOURCE ONLY generic disjunction of independently proved positive
    physical GridSpan checkers for the SAME exact scope B. Each record
    contains its actual conditional row proof. No candidate row/geometry
    assignment may fill the soundness field. No width `.all` computed. -/
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.Reduction980
namespace RectangularH3.DotFiniteNarrow2039
open RectangularH3.DotFiniteCoverage2039

structure GridPaidSoundChecker2039 (B : Scope) where
  check : RankRow2039 → Bool
  sound : ∀ x, check x=true → ExactGridRowCover2039 B x

def gridPaidChecksOr2039 {B : Scope} (checks : List (GridPaidSoundChecker2039 B))
    (x : RankRow2039) : Bool := checks.any fun s => s.check x

theorem gridPaidChecksOr_sound2039 {B : Scope} (checks : List (GridPaidSoundChecker2039 B)) :
    ∀x,gridPaidChecksOr2039 checks x=true→ExactGridRowCover2039 B x := by
  intro x h
  unfold gridPaidChecksOr2039 at h
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp h
  exact s.sound x hs

/-- Direct accepted width consumer stays generic in the old and paid proof
    lists. Local widths may use different lists; aggregate their actual
    Box193(AtWidth ...) proofs rather than dependent same-checker data. -/
theorem executableSliceGrid_of_paidRecords2039 {B : Scope}
    (keep : RankRow2039 → Bool) (wit : ExecutableDPWitness2039)
    (oldCheck : RankRow2039 → Bool) (paid : List (GridPaidSoundChecker2039 B))
    {rCap a b : Nat}
    (oldSound : ∀ x,oldCheck x=true→¬ExactRowGuard2039 B x)
    (cert : (executableResidualSlice2039 keep wit rCap a b).all
      (fun x=>oldCheck x || gridPaidChecksOr2039 paid x)=true) :
    ∀x∈executableResidualSlice2039 keep wit rCap a b,ExactGridRowCover2039 B x :=
  executableSliceGrid_of_partition2039 keep wit oldCheck (gridPaidChecksOr2039 paid)
    oldSound (gridPaidChecksOr_sound2039 paid) cert

#print axioms gridPaidChecksOr_sound2039
#print axioms executableSliceGrid_of_paidRecords2039
end RectangularH3.DotFiniteNarrow2039
